/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.ResiduePartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Shift Coordinates, Pair-Orbit Invariants, and Exact Pair Stabilizer Periods

Computable canonical shift coordinates for component-wise cyclic shifts on `Fin v`, symmetric
shift-invariant pair-orbit keys, exact pair stabilizer periods (`lcm` across distinct orbits and
halved period for half-turn antipodal pairs), and verified merge-sort and key-bucketing primitives
for base-block orbit verification.

## Main declarations

- **Bounded arithmetic & shift component coordinates (`BlockDesign`)**:
  - `BlockDesign.gcdFuel`, `BlockDesign.modInvLoop`, `BlockDesign.modInvFuel`,
    `BlockDesign.CyclicShiftComponent`, `BlockDesign.prepShiftComps`,
    `BlockDesign.shiftCoord`, `BlockDesign.ShiftCompsValid`,
    `BlockDesign.prepShiftComps_valid`, `BlockDesign.shiftCoord_shift`,
    `BlockDesign.shiftCoord_inj`, `BlockDesign.cyclicShiftNat_eq_self_iff`.
- **Pair-orbit keys & exact stabilizer periods (`BlockDesign`)**:
  - `BlockDesign.PairOrbitKey`, `BlockDesign.pairOrbitKeyLt`, `BlockDesign.pairOrbitKeyPer`,
    `BlockDesign.pairOrbitKeyPer_symm`, `BlockDesign.pairOrbitKeyPer_shift`,
    `BlockDesign.pairShift_eq_iff`.
- **List pairs, key buckets & merge-sort uniqueness (`BlockDesign`)**:
  - `BlockDesign.listNodupBool`, `BlockDesign.listPairs`, `BlockDesign.shiftPairEq`,
    `BlockDesign.insertKeyBucket`, `BlockDesign.buildKeyBuckets`,
    `BlockDesign.mergeKeyByFst`, `BlockDesign.splitKeyAlternating`,
    `BlockDesign.mergeSortKeyByFst`, `BlockDesign.strictlySortedKeyByFst`,
    `BlockDesign.mem_mergeSortKeyByFst`, `BlockDesign.eq_of_strictlySortedKeyByFst`,
    `BlockDesign.nodup_of_listNodupBool`, `BlockDesign.mem_listPairs_of_mem`,
    `BlockDesign.buildKeyBuckets_mem`.

## References

* Anthony D. Forbes, *Group divisible designs with block size five: direct constructions*,
  arXiv:2211.14124 (2022) (source licensed under CC BY 4.0).
-/

namespace BlockDesign

/-! ### Computable Coordinate, Key-Period, Bucketing, and Merge-Sort Definitions -/

@[expose] public section

/-- Fuel-bounded Euclidean greatest common divisor returning `some (Nat.gcd a b)` on termination. -/
def gcdFuel : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, a, 0 => some a
  | fuel + 1, a, b + 1 => gcdFuel fuel (b + 1) (a % (b + 1))

/-- Fuel-bounded extended Euclidean modular inverse loop in pure `ℕ` arithmetic maintaining
`a ≡ ta * u (mod p)` and `b ≡ tb * u (mod p)` with `0 ≤ ta, tb < p`. -/
def modInvLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, ta, _ => ta
  | _ + 1, _, 0, ta, _ => ta
  | fuel + 1, a, b, ta, tb =>
    let q := a / b
    let r := a % b
    let tNext := (ta + p - (q * tb) % p) % p
    modInvLoop p fuel b r tb tNext

/-- Fuel-bounded candidate modular inverse of `u` modulo `p` (verified explicitly by congruence). -/
def modInvFuel (fuel p u : ℕ) : ℕ :=
  if p ≤ 1 then 0
  else modInvLoop p fuel p (u % p) 0 1

/-- A precomputed cyclic shift component recording its component index, start offset, length,
step size, greatest common divisor `gcd(len, step)`, orbit period `len / gcdVal`, and verified
modular inverse of `step / gcdVal` modulo `period`. -/
structure CyclicShiftComponent where
  /-- Zero-based index of this component in the shift component list. -/
  idx : ℕ
  /-- Start offset of this contiguous component interval. -/
  off : ℕ
  /-- Length `n` of this component interval. -/
  len : ℕ
  /-- Translation step `s` of this component. -/
  step : ℕ
  /-- Greatest common divisor `d = gcd(n, s)`. -/
  gcdVal : ℕ
  /-- Orbit period `p = n / d`. -/
  period : ℕ
  /-- Modular inverse of `s / d` modulo `p`. -/
  stepInv : ℕ

/-- Precompute and verify `CyclicShiftComponent` records for a shift component list `C`. -/
def prepShiftComps : List (ℕ × ℕ) → ℕ → ℕ → Option (List CyclicShiftComponent)
  | [], _, _ => some []
  | (n, s) :: rest, idx, off =>
    match gcdFuel 32 n s with
    | none => none
    | some d =>
      if d = 0 ∨ n = 0 ∨ s = 0 ∨ n % d ≠ 0 ∨ s % d ≠ 0 then none
      else
        let p := n / d
        let u := s / d
        let uInv := modInvFuel 32 p u
        if (u * uInv) % p = 1 % p then
          match prepShiftComps rest (idx + 1) (off + n) with
          | none => none
          | some tl => some (⟨idx, off, n, s, d, p, uInv⟩ :: tl)
        else none

/-- Canonical shift coordinate `(compIdx, orbitResidue, orbitTime, period)` of a point `x`. -/
def shiftCoord : List CyclicShiftComponent → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | [], _ => none
  | c :: rest, x =>
    if x < c.off + c.len then
      let y := x - c.off
      some (c.idx, y % c.gcdVal, ((y / c.gcdVal) * c.stepInv) % c.period, c.period)
    else shiftCoord rest x

/-- Five-tuple pair-orbit invariant `(a₁, r₁, a₂, r₂, phase)`. -/
abbrev PairOrbitKey := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Strict lexicographic ordering on `PairOrbitKey`. -/
def pairOrbitKeyLt (k₁ k₂ : PairOrbitKey) : Bool :=
  if k₁.1 ≠ k₂.1 then decide (k₁.1 < k₂.1)
  else if k₁.2.1 ≠ k₂.2.1 then decide (k₁.2.1 < k₂.2.1)
  else if k₁.2.2.1 ≠ k₂.2.2.1 then decide (k₁.2.2.1 < k₂.2.2.1)
  else if k₁.2.2.2.1 ≠ k₂.2.2.2.1 then decide (k₁.2.2.2.1 < k₂.2.2.2.1)
  else decide (k₁.2.2.2.2 < k₂.2.2.2.2)

/-- Canonical symmetric shift-invariant pair key and exact pair stabilizer period of `{x, y}`. -/
def pairOrbitKeyPer (pc : List CyclicShiftComponent) (x y : ℕ) : Option (PairOrbitKey × ℕ) :=
  match shiftCoord pc x, shiftCoord pc y with
  | some (a₁, r₁, t₁, p₁), some (a₂, r₂, t₂, p₂) =>
    if a₁ < a₂ ∨ (a₁ = a₂ ∧ r₁ < r₂) then
      match gcdFuel 32 p₁ p₂ with
      | none => none
      | some g =>
        if g = 0 then none
        else
          let delta := (t₂ + g - t₁ % g) % g
          some ((a₁, r₁, a₂, r₂, delta), p₁ * (p₂ / g))
    else if a₂ < a₁ ∨ (a₂ = a₁ ∧ r₂ < r₁) then
      match gcdFuel 32 p₂ p₁ with
      | none => none
      | some g =>
        if g = 0 then none
        else
          let delta := (t₁ + g - t₂ % g) % g
          some ((a₂, r₂, a₁, r₁, delta), p₂ * (p₁ / g))
    else
      let d₁ := (t₂ + p₁ - t₁) % p₁
      let d₂ := (t₁ + p₁ - t₂) % p₁
      let phase := if d₁ ≤ d₂ then d₁ else d₂
      let per := if d₁ = d₂ then p₁ / 2 else p₁
      some ((a₁, r₁, a₁, r₁, phase), per)
  | _, _ => none

/-- Boolean duplicate-freedom check on a list of natural numbers. -/
def listNodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupBool xs

/-- Unordered pairs `(x, y)` extracted in order from a list of natural numbers. -/
def listPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ listPairs xs

/-- Boolean check that shifting `{u₀, w₀}` by `step` under `C` equals `{u, w}`. -/
def shiftPairEq (C : List (ℕ × ℕ)) (step u₀ w₀ u w : ℕ) : Bool :=
  let u' := cyclicShiftNat C step u₀
  let w' := cyclicShiftNat C step w₀
  (u' == u && w' == w) || (u' == w && w' == u)

/-- Insert a pair-period record into an association list of buckets keyed by `PairOrbitKey`. -/
def insertKeyBucket (k : PairOrbitKey) (item : (ℕ × ℕ) × ℕ) :
    List (PairOrbitKey × List ((ℕ × ℕ) × ℕ)) → List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))
  | [] => [(k, [item])]
  | (k', items) :: rest =>
    if k == k' then (k', item :: items) :: rest
    else (k', items) :: insertKeyBucket k item rest

/-- Group a list of pairs into `PairOrbitKey` buckets recording each pair's exact period. -/
def buildKeyBuckets (pc : List CyclicShiftComponent) :
    List (ℕ × ℕ) → Option (List (PairOrbitKey × List ((ℕ × ℕ) × ℕ)))
  | [] => some []
  | (u, w) :: rest =>
    match pairOrbitKeyPer pc u w, buildKeyBuckets pc rest with
    | some (k, S), some bs => some (insertKeyBucket k ((u, w), S) bs)
    | _, _ => none

/-- Fuel-bounded merge of two lists of `(PairOrbitKey, blockIdx)` pairs ordered by
`pairOrbitKeyLt`. -/
def mergeKeyByFst : ℕ → List (PairOrbitKey × ℕ) → List (PairOrbitKey × ℕ) →
    List (PairOrbitKey × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if pairOrbitKeyLt x.1 y.1 then x :: mergeKeyByFst fuel xs (y :: ys)
    else y :: mergeKeyByFst fuel (x :: xs) ys

/-- Split a list into alternating halves for merge sort. -/
def splitKeyAlternating :
    List (PairOrbitKey × ℕ) → List (PairOrbitKey × ℕ) × List (PairOrbitKey × ℕ)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let p := splitKeyAlternating rest
    (x :: p.1, y :: p.2)

/-- Fuel-bounded merge sort of `(PairOrbitKey, blockIdx)` entries by key. -/
def mergeSortKeyByFst : ℕ → List (PairOrbitKey × ℕ) → List (PairOrbitKey × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let p := splitKeyAlternating xs
    mergeKeyByFst xs.length (mergeSortKeyByFst fuel p.1) (mergeSortKeyByFst fuel p.2)

/-- Boolean check that a list of `(PairOrbitKey, blockIdx)` pairs has strictly increasing keys. -/
def strictlySortedKeyByFst : List (PairOrbitKey × ℕ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => pairOrbitKeyLt x.1 y.1 && strictlySortedKeyByFst (y :: rest)

end

/-! ### Invariance, Periodicity, Sorting, and Bucketing Proofs -/

public section

section CoordinatesAndPairPeriods

@[simp]
lemma gcdFuel_zero (a b : ℕ) : gcdFuel 0 a b = none := by rfl

@[simp]
lemma shiftCoord_nil (x : ℕ) : shiftCoord [] x = none := by rfl

@[simp]
lemma listNodupBool_nil : listNodupBool [] = true := by rfl

@[simp]
lemma listPairs_nil : listPairs [] = [] := by rfl

@[simp]
lemma listPairs_cons (x : ℕ) (xs : List ℕ) :
    listPairs (x :: xs) = xs.map (x, ·) ++ listPairs xs := by rfl

lemma shiftPairEq_eq_true_iff (C : List (ℕ × ℕ)) (step u₀ w₀ u w : ℕ) :
    shiftPairEq C step u₀ w₀ u w = true ↔
      (cyclicShiftNat C step u₀ = u ∧ cyclicShiftNat C step w₀ = w) ∨
      (cyclicShiftNat C step u₀ = w ∧ cyclicShiftNat C step w₀ = u) := by
  simp [shiftPairEq]

@[simp]
lemma insertKeyBucket_nil (k : PairOrbitKey) (item : (ℕ × ℕ) × ℕ) :
    insertKeyBucket k item [] = [(k, [item])] := by rfl

@[simp]
lemma buildKeyBuckets_nil (pc : List CyclicShiftComponent) :
    buildKeyBuckets pc [] = some [] := by rfl

@[simp]
lemma mergeSortKeyByFst_zero (xs : List (PairOrbitKey × ℕ)) :
    mergeSortKeyByFst 0 xs = xs := by rfl

@[simp]
lemma strictlySortedKeyByFst_nil : strictlySortedKeyByFst [] = true := by rfl

@[simp]
lemma strictlySortedKeyByFst_singleton (x : PairOrbitKey × ℕ) :
    strictlySortedKeyByFst [x] = true := by rfl

@[simp]
lemma pairOrbitKeyLt_irrefl (k : PairOrbitKey) : pairOrbitKeyLt k k = false := by
  simp [pairOrbitKeyLt]

private lemma gcdFuel_eq_some {fuel a b d : ℕ} (h : gcdFuel fuel a b = some d) :
    d = Nat.gcd a b := by
  induction fuel generalizing a b with
  | zero => simp [gcdFuel] at h
  | succ n ih =>
    cases b with
    | zero =>
      simp only [gcdFuel, Option.some.injEq] at h
      simpa using h.symm
    | succ b' =>
      rw [gcdFuel] at h
      rw [ih h, Nat.gcd_comm (b' + 1), ← Nat.gcd_rec, Nat.gcd_comm]

/-- Invariant satisfied by a verified list `pc` of `CyclicShiftComponent` records starting at
component index `idx` and offset `off` for shift list `C`. -/
def ShiftCompsValid (C : List (ℕ × ℕ)) (idx off : ℕ) (pc : List CyclicShiftComponent) : Prop :=
  (∀ c ∈ pc, 0 < c.len ∧ 0 < c.step ∧ 0 < c.gcdVal ∧ 0 < c.period ∧
    c.gcdVal * c.period = c.len ∧ c.gcdVal * (c.step / c.gcdVal) = c.step ∧
    ((c.step / c.gcdVal) * c.stepInv) % c.period = 1 % c.period) ∧
  (pc.map fun c ↦ (c.off, c.len, c.step)) = withOffsets C off ∧
  (∀ c ∈ pc, idx ≤ c.idx) ∧
  (pc.map CyclicShiftComponent.idx).Nodup

/-- Successful `prepShiftComps` guarantees `ShiftCompsValid`. -/
theorem prepShiftComps_valid {C : List (ℕ × ℕ)} {idx off : ℕ}
    {pc : List CyclicShiftComponent} (h : prepShiftComps C idx off = some pc) :
    ShiftCompsValid C idx off pc := by
  induction C generalizing idx off pc with
  | nil =>
    simp only [prepShiftComps, Option.some.injEq] at h
    subst h
    exact ⟨by simp, rfl, by simp, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨n, s⟩
    simp only [prepShiftComps] at h
    cases hgcd : gcdFuel 32 n s with
    | none => simp [hgcd] at h
    | some d =>
      simp only [hgcd] at h
      split_ifs at h with hbad hinv
      cases htl : prepShiftComps rest (idx + 1) (off + n) with
      | none => simp [htl] at h
      | some tl =>
        simp only [htl, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3, h4⟩ := ih htl
        push Not at hbad
        obtain ⟨hd0, hn0, hs0, hnd, hsd⟩ := hbad
        have hdn : d * (n / d) = n := by have := Nat.div_add_mod n d; omega
        have hds : d * (s / d) = s := by have := Nat.div_add_mod s d; omega
        have hp_pos : 0 < n / d :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hnd)) (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hmem
          · dsimp only
            exact ⟨by omega, by omega, by omega, hp_pos, hdn, hds, hinv⟩
          · exact h1 c hmem
        · simp [h2]
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hmem
          · exact le_rfl
          · have := h3 c hmem; omega
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, h4⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨c, hc, hci⟩
          have := h3 c hc; omega

private lemma shiftCoord_of_mem {C : List (ℕ × ℕ)} {off x : ℕ}
    {pc : List CyclicShiftComponent}
    (hmap_all : (pc.map fun c ↦ (c.off, c.len, c.step)) = withOffsets C off)
    (c : CyclicShiftComponent) (hc : c ∈ pc)
    (hlo : c.off ≤ x) (hhi : x < c.off + c.len) :
    shiftCoord pc x =
      some (c.idx, (x - c.off) % c.gcdVal,
        (((x - c.off) / c.gcdVal) * c.stepInv) % c.period, c.period) := by
  induction pc generalizing C off with
  | nil => simp at hc
  | cons c₀ rest ih =>
    cases C with
    | nil => simp at hmap_all
    | cons p Ctl =>
      rcases p with ⟨n₀, s₀⟩
      simp only [List.map_cons, withOffsets_cons, List.cons.injEq] at hmap_all
      rcases hmap_all with ⟨hhead, htail⟩
      rcases Prod.mk.inj hhead with ⟨hoff0, hns0⟩
      rcases Prod.mk.inj hns0 with ⟨hlen0, _⟩
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · simp [shiftCoord, hhi]
      · have hge : off + n₀ ≤ c.off := by
          have hmem' : (c.off, c.len, c.step) ∈ withOffsets Ctl (off + n₀) := by
            rw [← htail]; exact List.mem_map_of_mem hmem
          have haux : ∀ (L : List (ℕ × ℕ)) (o : ℕ),
              (c.off, c.len, c.step) ∈ withOffsets L o → o ≤ c.off := by
            intro L
            induction L with
            | nil => intro o h; simp at h
            | cons q tl ihL =>
              rcases q with ⟨qa, qb⟩
              intro o h
              simp only [withOffsets_cons, List.mem_cons] at h
              rcases h with h1 | h2
              · have := congrArg Prod.fst h1; omega
              · have := ihL (o + qa) h2; omega
          exact haux Ctl (off + n₀) hmem'
        have hnot : ¬ x < c₀.off + c₀.len := by omega
        simp only [shiftCoord, hnot, ↓reduceIte]
        exact ih htail hmem

private lemma shiftCoord_exists {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x : ℕ} (hx : x < shiftTotal C) :
    ∃ c ∈ pc, c.off ≤ x ∧ x < c.off + c.len ∧
      shiftCoord pc x =
        some (c.idx, (x - c.off) % c.gcdVal,
          (((x - c.off) / c.gcdVal) * c.stepInv) % c.period, c.period) := by
  obtain ⟨a, n, s, hmem, hlo, hhi⟩ :=
    mem_withOffsets_exists C 0 x (Nat.zero_le x) (by simpa [shiftTotal_def] using hx)
  rw [← hv.2.1, List.mem_map] at hmem
  rcases hmem with ⟨c, hc, hceq⟩
  rcases Prod.mk.inj hceq with ⟨ha, hns⟩
  rcases Prod.mk.inj hns with ⟨hn, _⟩
  subst ha; subst hn
  exact ⟨c, hc, hlo, hhi, shiftCoord_of_mem hv.2.1 c hc hlo hhi⟩

private lemma shiftCoord_exists_tuple {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x : ℕ} (hx : x < shiftTotal C) :
    ∃ a r t p, shiftCoord pc x = some (a, r, t, p) ∧ 0 < p ∧ t < p := by
  obtain ⟨c, hcm, _, _, hxeq⟩ := shiftCoord_exists hv hx
  have hp : 0 < c.period := (hv.1 c hcm).2.2.2.1
  exact ⟨c.idx, (x - c.off) % c.gcdVal, (((x - c.off) / c.gcdVal) * c.stepInv) % c.period,
    c.period, hxeq, hp, Nat.mod_lt _ hp⟩

/-- Shifting `x` by `j` advances the canonical orbit-time coordinate by `j` modulo the period
while preserving component index and orbit residue. -/
theorem shiftCoord_shift {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x a r t p : ℕ} (hx : x < shiftTotal C)
    (hc : shiftCoord pc x = some (a, r, t, p)) (j : ℕ) :
    shiftCoord pc (cyclicShiftNat C j x) = some (a, r, (t + j) % p, p) := by
  obtain ⟨c, hcmem, hlo, hhi, hceq⟩ := shiftCoord_exists hv hx
  rw [hceq, Option.some.injEq] at hc
  rcases Prod.mk.inj hc with ⟨ha, hrest1⟩
  rcases Prod.mk.inj hrest1 with ⟨hr, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨ht, hp⟩
  subst ha; subst hr; subst ht; subst hp
  obtain ⟨hlen_pos, _, hd_pos, hp_pos, hdn, hds, hinv⟩ := hv.1 c hcmem
  have hwo : (c.off, c.len, c.step) ∈ withOffsets C 0 := by
    rw [← hv.2.1]; exact List.mem_map_of_mem hcmem
  have hsh : cyclicShiftNat C j x = c.off + (x - c.off + c.step * j) % c.len :=
    cyclicShiftNatAux_of_mem_withOffsets C 0 j x c.off c.len c.step hwo hlo hhi
  have hsh_lt : (x - c.off + c.step * j) % c.len < c.len := Nat.mod_lt _ hlen_pos
  have hcoord' := shiftCoord_of_mem hv.2.1 c hcmem (x := cyclicShiftNat C j x) (by omega) (by omega)
  rw [hcoord', hsh, Nat.add_sub_cancel_left]
  set y := x - c.off
  set u := c.step / c.gcdVal
  have hy_decomp : y + c.step * j = c.gcdVal * (y / c.gcdVal + u * j) + y % c.gcdVal := by
    have h1 := Nat.div_add_mod y c.gcdVal
    nlinarith [hds]
  have hr_lt : y % c.gcdVal < c.gcdVal := Nat.mod_lt y hd_pos
  have hmod_len : (y + c.step * j) % c.len =
      c.gcdVal * ((y / c.gcdVal + u * j) % c.period) + y % c.gcdVal := by
    rw [hy_decomp, ← hdn]
    set Q := y / c.gcdVal + u * j
    have hQ : c.gcdVal * Q + y % c.gcdVal =
        (c.gcdVal * c.period) * (Q / c.period) +
          (c.gcdVal * (Q % c.period) + y % c.gcdVal) := by
      have := Nat.div_add_mod Q c.period
      nlinarith
    have hrem_lt : c.gcdVal * (Q % c.period) + y % c.gcdVal < c.gcdVal * c.period := by
      have hqm : Q % c.period + 1 ≤ c.period := Nat.mod_lt Q hp_pos
      calc c.gcdVal * (Q % c.period) + y % c.gcdVal
          < c.gcdVal * (Q % c.period) + c.gcdVal := by omega
        _ = c.gcdVal * (Q % c.period + 1) := by ring
        _ ≤ c.gcdVal * c.period := Nat.mul_le_mul_left c.gcdVal hqm
    rw [hQ, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod_len]
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · dsimp only
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  · dsimp only
    rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    rw [Nat.mod_mul_mod, add_mul, Nat.add_mod]
    have hmul_j : (u * j * c.stepInv) % c.period = j % c.period := by
      have hrew : u * j * c.stepInv = (u * c.stepInv) * j := by ring
      rw [hrew, Nat.mul_mod, hinv, ← Nat.mul_mod, one_mul]
    rw [hmul_j, ← Nat.add_mod, Nat.mod_add_mod]

private lemma comp_eq_of_idx_eq {pc : List CyclicShiftComponent}
    (hnd : (pc.map CyclicShiftComponent.idx).Nodup)
    {cx cy : CyclicShiftComponent} (hcx : cx ∈ pc) (hcy : cy ∈ pc) (hidx : cx.idx = cy.idx) :
    cx = cy := by
  induction pc with
  | nil => simp at hcx
  | cons c₀ tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hcx hcy
    rcases hcx with rfl | hx' <;> rcases hcy with rfl | hy'
    · rfl
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨cy, hy', hidx.symm⟩)
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨cx, hx', hidx⟩)
    · exact ih hnd.2 hx' hy'

/-- The canonical shift coordinate map `shiftCoord pc` is injective on
`{0, ..., shiftTotal C - 1}`. -/
theorem shiftCoord_inj {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x y : ℕ} (hx : x < shiftTotal C) (hy : y < shiftTotal C)
    (heq : shiftCoord pc x = shiftCoord pc y) : x = y := by
  obtain ⟨cx, hcx, hxlo, hxhi, hxeq⟩ := shiftCoord_exists hv hx
  obtain ⟨cy, hcy, hylo, hyhi, hyeq⟩ := shiftCoord_exists hv hy
  rw [hxeq, hyeq, Option.some.injEq] at heq
  rcases Prod.mk.inj heq with ⟨hidx, hrest1⟩
  rcases Prod.mk.inj hrest1 with ⟨hrem, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨ht, _⟩
  have hc_eq : cx = cy := comp_eq_of_idx_eq hv.2.2.2 hcx hcy hidx
  subst hc_eq
  obtain ⟨_, _, hd_pos, hp_pos, hdn, _, hinv⟩ := hv.1 cx hcx
  set qx := (x - cx.off) / cx.gcdVal
  set qy := (y - cx.off) / cx.gcdVal
  set u := cx.step / cx.gcdVal
  have hqx_lt : qx < cx.period := Nat.div_lt_of_lt_mul (by rw [hdn]; omega)
  have hqy_lt : qy < cx.period := Nat.div_lt_of_lt_mul (by rw [hdn]; omega)
  have hq_eq : qx = qy := by
    have h1 : (qx * cx.stepInv * u) % cx.period = (qy * cx.stepInv * u) % cx.period := by
      rw [Nat.mul_mod, ht, ← Nat.mul_mod]
    have h2 : ∀ q, q < cx.period → (q * cx.stepInv * u) % cx.period = q := fun q hq ↦ by
      have hrew : q * cx.stepInv * u = q * (u * cx.stepInv) := by ring
      rw [hrew, Nat.mul_mod, hinv, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hq]
    rw [h2 qx hqx_lt, h2 qy hqy_lt] at h1
    exact h1
  have hdx := Nat.div_add_mod (x - cx.off) cx.gcdVal
  have hdy := Nat.div_add_mod (y - cx.off) cx.gcdVal
  change cx.gcdVal * qx + (x - cx.off) % cx.gcdVal = x - cx.off at hdx
  change cx.gcdVal * qy + (y - cx.off) % cx.gcdVal = y - cx.off at hdy
  rw [hq_eq, hrem] at hdx
  omega

/-- A point `x` with canonical period `p` is fixed by `cyclicShiftNat C j` iff `p ∣ j`. -/
theorem cyclicShiftNat_eq_self_iff {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) (hC : shiftCompsValid C = true)
    {x a r t p : ℕ} (hx : x < shiftTotal C) (hc : shiftCoord pc x = some (a, r, t, p)) (j : ℕ) :
    cyclicShiftNat C j x = x ↔ p ∣ j := by
  have ht_lt : t < p := by
    obtain ⟨c, hcmem, _, _, hceq⟩ := shiftCoord_exists hv hx
    rw [hceq, Option.some.injEq] at hc
    rcases Prod.mk.inj hc with ⟨_, h1⟩
    rcases Prod.mk.inj h1 with ⟨_, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact Nat.mod_lt _ (hv.1 c hcmem).2.2.2.1
  have hsh := shiftCoord_shift hv hx hc j
  constructor
  · intro heq
    rw [heq, hc, Option.some.injEq] at hsh
    have hmod : (t + j) % p = t := (congrArg (fun q ↦ q.2.2.1) hsh).symm
    have hj0 : j % p = 0 := by
      have h1 : (t + j % p) % p = t := by rwa [Nat.add_mod_mod]
      have hlt : j % p < p := Nat.mod_lt j (by omega)
      by_cases hsum : t + j % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h2 : (t + j % p) % p = t + j % p - p := by
          have : t + j % p - p < p := by omega
          calc (t + j % p) % p = ((t + j % p - p) + p) % p := by congr 1; omega
            _ = (t + j % p - p) % p := Nat.add_mod_right _ _
            _ = t + j % p - p := Nat.mod_eq_of_lt this
        rw [h2] at h1; omega
    exact Nat.dvd_of_mod_eq_zero hj0
  · intro hdvd
    rcases hdvd with ⟨k, rfl⟩
    have hmod : (t + p * k) % p = t := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_lt]
    rw [hmod] at hsh
    exact shiftCoord_inj hv (cyclicShiftNat_lt hC (p * k) hx) hx (hsh.trans hc.symm)

private lemma shiftCoord_same_idx_same_period {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x y a r₁ t₁ p₁ r₂ t₂ p₂ : ℕ}
    (hx : x < shiftTotal C) (hy : y < shiftTotal C)
    (hcx : shiftCoord pc x = some (a, r₁, t₁, p₁))
    (hcy : shiftCoord pc y = some (a, r₂, t₂, p₂)) : p₁ = p₂ := by
  obtain ⟨cx, hcxm, _, _, hxeq⟩ := shiftCoord_exists hv hx
  obtain ⟨cy, hcym, _, _, hyeq⟩ := shiftCoord_exists hv hy
  rw [hxeq, Option.some.injEq] at hcx
  rw [hyeq, Option.some.injEq] at hcy
  have hidx : cx.idx = cy.idx := (congrArg Prod.fst hcx).trans (congrArg Prod.fst hcy).symm
  have hp1 : cx.period = p₁ := congrArg (fun q ↦ q.2.2.2) hcx
  have hp2 : cy.period = p₂ := congrArg (fun q ↦ q.2.2.2) hcy
  have hc_eq : cx = cy := comp_eq_of_idx_eq hv.2.2.2 hcxm hcym hidx
  rw [← hp1, hc_eq, hp2]

/-- The pair-orbit key and exact stabilizer period are symmetric in `(x, y)`. -/
theorem pairOrbitKeyPer_symm {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x y : ℕ} (hx : x < shiftTotal C) (hy : y < shiftTotal C) :
    pairOrbitKeyPer pc x y = pairOrbitKeyPer pc y x := by
  obtain ⟨a₁, r₁, t₁, p₁, hxeq, _, _⟩ := shiftCoord_exists_tuple hv hx
  obtain ⟨a₂, r₂, t₂, p₂, hyeq, _, _⟩ := shiftCoord_exists_tuple hv hy
  simp only [pairOrbitKeyPer, hxeq, hyeq]
  by_cases hlt : a₁ < a₂ ∨ (a₁ = a₂ ∧ r₁ < r₂)
  · have hgt : ¬ (a₂ < a₁ ∨ (a₂ = a₁ ∧ r₂ < r₁)) := by omega
    simp only [hlt, hgt, ↓reduceIte]
  · by_cases hgt : a₂ < a₁ ∨ (a₂ = a₁ ∧ r₂ < r₁)
    · simp only [hlt, hgt, ↓reduceIte]
    · have ha : a₁ = a₂ := by omega
      have hr : r₁ = r₂ := by omega
      have hp : p₁ = p₂ := shiftCoord_same_idx_same_period hv hx hy hxeq (ha ▸ hyeq)
      simp only [hlt, hgt, ↓reduceIte]
      simp only [ha, hr, hp]
      congr 1
      refine Prod.ext ?_ ?_
      · dsimp only
        congr 4
        split_ifs <;> omega
      · dsimp only
        by_cases heq : (t₂ + p₂ - t₁) % p₂ = (t₁ + p₂ - t₂) % p₂
        · simp [heq]
        · have hne : (t₁ + p₂ - t₂) % p₂ ≠ (t₂ + p₂ - t₁) % p₂ := Ne.symm heq
          simp [heq, hne]

private lemma mod_diff_shift {t₁ t₂ j g : ℕ} (hg : 0 < g) :
    ((t₂ + j) + g - (t₁ + j) % g) % g = (t₂ + g - t₁ % g) % g := by
  have h1 : (t₁ + j) % g < g := Nat.mod_lt _ hg
  have h2 : t₁ % g < g := Nat.mod_lt _ hg
  have hdiv : ((t₁ + j) / g) * g + (t₁ + j) % g = t₁ + j := by
    have := Nat.div_add_mod (t₁ + j) g; linarith
  have hdiv1 : (t₁ / g) * g + t₁ % g = t₁ := by
    have := Nat.div_add_mod t₁ g; linarith
  have hLHS : ((t₂ + j + g - (t₁ + j) % g) + (t₁ + j)) % g = (t₂ + j) % g := by
    have hmul : ((t₁ + j) / g + 1) * g = ((t₁ + j) / g) * g + g := by ring
    have : t₂ + j + g - (t₁ + j) % g + (t₁ + j) = (t₂ + j) + ((t₁ + j) / g + 1) * g := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have hRHS : ((t₂ + g - t₁ % g) + (t₁ + j)) % g = (t₂ + j) % g := by
    have hmul : (t₁ / g + 1) * g = (t₁ / g) * g + g := by ring
    have : t₂ + g - t₁ % g + (t₁ + j) = (t₂ + j) + (t₁ / g + 1) * g := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have heq_add : ((t₂ + j + g - (t₁ + j) % g) % g + (t₁ + j) % g) % g =
      ((t₂ + g - t₁ % g) % g + (t₁ + j) % g) % g := by
    rw [← Nat.add_mod, hLHS, ← hRHS, Nat.add_mod]
  set A := (t₂ + j + g - (t₁ + j) % g) % g
  set B := (t₂ + g - t₁ % g) % g
  set D := (t₁ + j) % g
  have hA : A < g := Nat.mod_lt _ hg
  have hB : B < g := Nat.mod_lt _ hg
  have hD : D < g := Nat.mod_lt _ hg
  have hred : ∀ X, X < g → ¬ X + D < g → (X + D) % g = X + D - g := fun X hX hge ↦ by
    have hlt : X + D - g < g := by omega
    calc (X + D) % g = ((X + D - g) + g) % g := by congr 1; omega
      _ = (X + D - g) % g := Nat.add_mod_right _ _
      _ = X + D - g := Nat.mod_eq_of_lt hlt
  by_cases hAD : A + D < g <;> by_cases hBD : B + D < g
  · rw [Nat.mod_eq_of_lt hAD, Nat.mod_eq_of_lt hBD] at heq_add; omega
  · rw [Nat.mod_eq_of_lt hAD, hred B hB hBD] at heq_add; omega
  · rw [hred A hA hAD, Nat.mod_eq_of_lt hBD] at heq_add; omega
  · rw [hred A hA hAD, hred B hB hBD] at heq_add; omega

/-- Both the pair-orbit key and stabilizer period are invariant under simultaneous cyclic shift. -/
theorem pairOrbitKeyPer_shift {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) {x y : ℕ} (hx : x < shiftTotal C) (hy : y < shiftTotal C)
    (j : ℕ) :
    pairOrbitKeyPer pc (cyclicShiftNat C j x) (cyclicShiftNat C j y) =
      pairOrbitKeyPer pc x y := by
  obtain ⟨a₁, r₁, t₁, p₁, hxeq, hp₁, ht₁_lt⟩ := shiftCoord_exists_tuple hv hx
  obtain ⟨a₂, r₂, t₂, p₂, hyeq, _, ht₂_lt⟩ := shiftCoord_exists_tuple hv hy
  have hshx := shiftCoord_shift hv hx hxeq j
  have hshy := shiftCoord_shift hv hy hyeq j
  simp only [pairOrbitKeyPer, hxeq, hyeq, hshx, hshy]
  by_cases hlt : a₁ < a₂ ∨ (a₁ = a₂ ∧ r₁ < r₂)
  · simp only [hlt, ↓reduceIte]
    cases hgcd : gcdFuel 32 p₁ p₂ with
    | none => rfl
    | some g =>
      have hg_eq : g = Nat.gcd p₁ p₂ := gcdFuel_eq_some hgcd
      simp only []
      split_ifs with hg0
      · rfl
      · have hg_pos : 0 < g := by omega
        have hd1 : g ∣ p₁ := hg_eq ▸ Nat.gcd_dvd_left p₁ p₂
        have hd2 : g ∣ p₂ := hg_eq ▸ Nat.gcd_dvd_right p₁ p₂
        congr 3
        rw [Nat.mod_mod_of_dvd _ hd1]
        have h2 : ((t₂ + j) % p₂ + g - (t₁ + j) % g) % g =
            ((t₂ + j) + g - (t₁ + j) % g) % g := by
          have hle : (t₁ + j) % g ≤ g := le_of_lt (Nat.mod_lt _ hg_pos)
          have hsub : ∀ z, z + g - (t₁ + j) % g = z + (g - (t₁ + j) % g) := fun z ↦ by omega
          rw [hsub, hsub, Nat.add_mod, Nat.mod_mod_of_dvd _ hd2, ← Nat.add_mod]
        rw [h2, mod_diff_shift hg_pos]
  · by_cases hgt : a₂ < a₁ ∨ (a₂ = a₁ ∧ r₂ < r₁)
    · simp only [hlt, hgt, ↓reduceIte]
      cases hgcd : gcdFuel 32 p₂ p₁ with
      | none => rfl
      | some g =>
        have hg_eq : g = Nat.gcd p₂ p₁ := gcdFuel_eq_some hgcd
        simp only []
        split_ifs with hg0
        · rfl
        · have hg_pos : 0 < g := by omega
          have hd1 : g ∣ p₂ := hg_eq ▸ Nat.gcd_dvd_left p₂ p₁
          have hd2 : g ∣ p₁ := hg_eq ▸ Nat.gcd_dvd_right p₂ p₁
          congr 3
          rw [Nat.mod_mod_of_dvd _ hd1]
          have h2 : ((t₁ + j) % p₁ + g - (t₂ + j) % g) % g =
              ((t₁ + j) + g - (t₂ + j) % g) % g := by
            have hle : (t₂ + j) % g ≤ g := le_of_lt (Nat.mod_lt _ hg_pos)
            have hsub : ∀ z, z + g - (t₂ + j) % g = z + (g - (t₂ + j) % g) := fun z ↦ by omega
            rw [hsub, hsub, Nat.add_mod, Nat.mod_mod_of_dvd _ hd2, ← Nat.add_mod]
          rw [h2, mod_diff_shift hg_pos]
    · have ha : a₁ = a₂ := by omega
      have hp : p₁ = p₂ := shiftCoord_same_idx_same_period hv hx hy hxeq (ha ▸ hyeq)
      simp only [hlt, hgt, ↓reduceIte]
      have hdiff1 : ((t₂ + j) % p₂ + p₁ - (t₁ + j) % p₁) % p₁ = (t₂ + p₁ - t₁) % p₁ := by
        rw [← hp]
        have hle : (t₁ + j) % p₁ ≤ p₁ := le_of_lt (Nat.mod_lt _ hp₁)
        have hsub : ∀ z, z + p₁ - (t₁ + j) % p₁ = z + (p₁ - (t₁ + j) % p₁) := fun z ↦ by omega
        rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hsub, mod_diff_shift hp₁,
          Nat.mod_eq_of_lt ht₁_lt]
      have hdiff2 : ((t₁ + j) % p₁ + p₁ - (t₂ + j) % p₂) % p₁ = (t₁ + p₁ - t₂) % p₁ := by
        rw [← hp]
        have hle : (t₂ + j) % p₁ ≤ p₁ := le_of_lt (Nat.mod_lt _ hp₁)
        have hsub : ∀ z, z + p₁ - (t₂ + j) % p₁ = z + (p₁ - (t₂ + j) % p₁) := fun z ↦ by omega
        have ht₂' : t₂ % p₁ = t₂ := Nat.mod_eq_of_lt (hp ▸ ht₂_lt)
        rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hsub, mod_diff_shift hp₁, ht₂']
      rw [hdiff1, hdiff2]

/-- Exact pair stabilizer period characterization: for distinct points `x ≠ y` below
`shiftTotal C` with `pairOrbitKeyPer pc x y = some (k, S)`, the unordered pair `{x, y}` is fixed
by `cyclicShiftNat C j` if and only if `S ∣ j`. -/
theorem pairShift_eq_iff {C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    (hv : ShiftCompsValid C 0 0 pc) (hC : shiftCompsValid C = true)
    {x y : ℕ} (hx : x < shiftTotal C) (hy : y < shiftTotal C) (hxy : x ≠ y)
    {k : PairOrbitKey} {S : ℕ} (hkp : pairOrbitKeyPer pc x y = some (k, S)) (j : ℕ) :
    ((cyclicShiftNat C j x = x ∧ cyclicShiftNat C j y = y) ∨
      (cyclicShiftNat C j x = y ∧ cyclicShiftNat C j y = x)) ↔ S ∣ j := by
  obtain ⟨a₁, r₁, t₁, p₁, hxeq, hp₁, ht₁_lt⟩ := shiftCoord_exists_tuple hv hx
  obtain ⟨a₂, r₂, t₂, p₂, hyeq, _, ht₂_lt⟩ := shiftCoord_exists_tuple hv hy
  have hshx := shiftCoord_shift hv hx hxeq j
  have hshy := shiftCoord_shift hv hy hyeq j
  have hfixx := cyclicShiftNat_eq_self_iff hv hC hx hxeq j
  have hfixy := cyclicShiftNat_eq_self_iff hv hC hy hyeq j
  simp only [pairOrbitKeyPer, hxeq, hyeq] at hkp
  by_cases hlt : a₁ < a₂ ∨ (a₁ = a₂ ∧ r₁ < r₂)
  · simp only [hlt, ↓reduceIte] at hkp
    cases hgcd : gcdFuel 32 p₁ p₂ with
    | none => simp [hgcd] at hkp
    | some g =>
      simp only [hgcd] at hkp
      split_ifs at hkp with hg0
      simp only [Option.some.injEq, Prod.mk.injEq] at hkp
      have hS : S = p₁ * (p₂ / g) := hkp.2.symm
      have hg_eq : g = Nat.gcd p₁ p₂ := gcdFuel_eq_some hgcd
      have hS_lcm : S = Nat.lcm p₁ p₂ := by
        rw [hS, hg_eq, Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right p₁ p₂)]
      have hnoswap : ¬ (cyclicShiftNat C j x = y ∧ cyclicShiftNat C j y = x) := by
        rintro ⟨h1, _⟩
        rw [h1, hyeq, Option.some.injEq] at hshx
        rcases Prod.mk.inj hshx with ⟨ha_eq, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hr_eq, _⟩
        omega
      rw [or_iff_left hnoswap, hfixx, hfixy, hS_lcm, Nat.lcm_dvd_iff]
  · by_cases hgt : a₂ < a₁ ∨ (a₂ = a₁ ∧ r₂ < r₁)
    · simp only [hlt, hgt, ↓reduceIte] at hkp
      cases hgcd : gcdFuel 32 p₂ p₁ with
      | none => simp [hgcd] at hkp
      | some g =>
        simp only [hgcd] at hkp
        split_ifs at hkp with hg0
        simp only [Option.some.injEq, Prod.mk.injEq] at hkp
        have hS : S = p₂ * (p₁ / g) := hkp.2.symm
        have hg_eq : g = Nat.gcd p₂ p₁ := gcdFuel_eq_some hgcd
        have hS_lcm : S = Nat.lcm p₂ p₁ := by
          rw [hS, hg_eq, Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right p₂ p₁)]
        have hnoswap : ¬ (cyclicShiftNat C j x = y ∧ cyclicShiftNat C j y = x) := by
          rintro ⟨h1, _⟩
          rw [h1, hyeq, Option.some.injEq] at hshx
          rcases Prod.mk.inj hshx with ⟨ha_eq, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hr_eq, _⟩
          omega
        rw [or_iff_left hnoswap, hfixx, hfixy, hS_lcm, Nat.lcm_dvd_iff, and_comm]
    · have ha : a₁ = a₂ := by omega
      have hr : r₁ = r₂ := by omega
      have hp : p₁ = p₂ := shiftCoord_same_idx_same_period hv hx hy hxeq (ha ▸ hyeq)
      simp only [hlt, hgt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hkp
      have ht_ne : t₁ ≠ t₂ := by
        intro hteq
        apply hxy
        apply shiftCoord_inj hv hx hy
        rw [hxeq, hyeq, ha, hr, hteq, hp]
      set d₁ := (t₂ + p₁ - t₁) % p₁
      set d₂ := (t₁ + p₁ - t₂) % p₁
      have hS : S = if d₁ = d₂ then p₁ / 2 else p₁ := hkp.2.symm
      have hd₁_pos : 0 < d₁ := by
        by_contra h0
        have hd0 : (t₂ + p₁ - t₁) % p₁ = 0 := by omega
        by_cases hle : t₁ ≤ t₂
        · have : t₂ + p₁ - t₁ = (t₂ - t₁) + p₁ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
      have hd_sum : d₁ + d₂ = p₁ := by
        by_cases hle : t₁ ≤ t₂
        · have hd1 : d₁ = t₂ - t₁ := by
            have : t₂ + p₁ - t₁ = (t₂ - t₁) + p₁ := by omega
            dsimp only [d₁]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hd2 : d₂ = t₁ + p₁ - t₂ := by
            dsimp only [d₂]; rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · have hd1 : d₁ = t₂ + p₁ - t₁ := by
            dsimp only [d₁]; rw [Nat.mod_eq_of_lt (by omega)]
          have hd2 : d₂ = t₁ - t₂ := by
            have : t₁ + p₁ - t₂ = (t₁ - t₂) + p₁ := by omega
            dsimp only [d₂]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hswap_iff : (cyclicShiftNat C j x = y ∧ cyclicShiftNat C j y = x) ↔
          j % p₁ = d₁ ∧ j % p₁ = d₂ := by
        have hstep : ∀ (a b : ℕ), a < p₁ → b < p₁ →
            ((a + j) % p₁ = b ↔ j % p₁ = (b + p₁ - a) % p₁) := by
          intro a b ha' hb'
          have h1 : (a + j) % p₁ = (a + j % p₁) % p₁ := (Nat.add_mod_mod a j p₁).symm
          rw [h1]
          have hjlt : j % p₁ < p₁ := Nat.mod_lt j hp₁
          by_cases hab : a ≤ b
          · have hba : (b + p₁ - a) % p₁ = b - a := by
              have : b + p₁ - a = (b - a) + p₁ := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hba]
            constructor
            · intro h
              by_cases hsum : a + j % p₁ < p₁
              · rw [Nat.mod_eq_of_lt hsum] at h; omega
              · have h2 : (a + j % p₁) % p₁ = a + j % p₁ - p₁ := by
                  have : a + j % p₁ - p₁ < p₁ := by omega
                  calc (a + j % p₁) % p₁ = ((a + j % p₁ - p₁) + p₁) % p₁ := by congr 1; omega
                    _ = (a + j % p₁ - p₁) % p₁ := Nat.add_mod_right _ _
                    _ = a + j % p₁ - p₁ := Nat.mod_eq_of_lt this
                rw [h2] at h; omega
            · intro h; rw [h, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb']
          · have hba : (b + p₁ - a) % p₁ = b + p₁ - a := Nat.mod_eq_of_lt (by omega)
            rw [hba]
            constructor
            · intro h
              by_cases hsum : a + j % p₁ < p₁
              · rw [Nat.mod_eq_of_lt hsum] at h; omega
              · have h2 : (a + j % p₁) % p₁ = a + j % p₁ - p₁ := by
                  have : a + j % p₁ - p₁ < p₁ := by omega
                  calc (a + j % p₁) % p₁ = ((a + j % p₁ - p₁) + p₁) % p₁ := by congr 1; omega
                    _ = (a + j % p₁ - p₁) % p₁ := Nat.add_mod_right _ _
                    _ = a + j % p₁ - p₁ := Nat.mod_eq_of_lt this
                rw [h2] at h; omega
            · intro h
              rw [h, show a + (b + p₁ - a) = b + p₁ by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hb']
        constructor
        · rintro ⟨h1, h2⟩
          have hc1 : shiftCoord pc (cyclicShiftNat C j x) = shiftCoord pc y := by rw [h1]
          have hc2 : shiftCoord pc (cyclicShiftNat C j y) = shiftCoord pc x := by rw [h2]
          rw [hshx, hyeq, Option.some.injEq] at hc1
          rw [hshy, hxeq, Option.some.injEq] at hc2
          have ht1 : (t₁ + j) % p₁ = t₂ := congrArg (fun q ↦ q.2.2.1) hc1
          have ht2 : (t₂ + j) % p₁ = t₁ := hp ▸ congrArg (fun q ↦ q.2.2.1) hc2
          exact ⟨(hstep t₁ t₂ ht₁_lt (hp ▸ ht₂_lt)).mp ht1,
            (hstep t₂ t₁ (hp ▸ ht₂_lt) ht₁_lt).mp ht2⟩
        · rintro ⟨h1, h2⟩
          have ht1 : (t₁ + j) % p₁ = t₂ := (hstep t₁ t₂ ht₁_lt (hp ▸ ht₂_lt)).mpr h1
          have ht2 : (t₂ + j) % p₂ = t₁ := hp ▸ (hstep t₂ t₁ (hp ▸ ht₂_lt) ht₁_lt).mpr h2
          constructor
          · apply shiftCoord_inj hv (cyclicShiftNat_lt hC j hx) hy
            rw [hshx, hyeq, ha, hr, ht1, hp]
          · apply shiftCoord_inj hv (cyclicShiftNat_lt hC j hy) hx
            rw [hshy, hxeq, ← ha, ← hr, ht2, ← hp]
      rw [hfixx, hfixy, ← hp, and_self, hswap_iff]
      by_cases hdeq : d₁ = d₂
      · simp only [hdeq, ↓reduceIte] at hS
        have hp_eq : p₁ = 2 * d₁ := by omega
        have hS_eq : S = d₁ := by omega
        rw [hS_eq]
        constructor
        · rintro (hp_dvd | ⟨hj1, _⟩)
          · rcases hp_dvd with ⟨m, rfl⟩
            exact ⟨2 * m, by rw [hp_eq]; ring⟩
          · exact Nat.dvd_of_mod_eq_zero (by
              have : d₁ ∣ p₁ := ⟨2, by omega⟩
              rw [← Nat.mod_mod_of_dvd j this, hj1, Nat.mod_self])
        · rintro ⟨m, rfl⟩
          set q := m / 2
          by_cases hm : m % 2 = 0
          · left
            have hm2 : 2 * q = m := by omega
            exact ⟨q, by rw [hp_eq, ← hm2]; ring⟩
          · right
            have hm2 : 2 * q + 1 = m := by omega
            have h1 : (d₁ * m) % p₁ = d₁ := by
              have hrew : d₁ * m = p₁ * q + d₁ := by
                rw [hp_eq, ← hm2]; ring
              rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            exact ⟨h1, hdeq ▸ h1⟩
      · simp only [hdeq, ↓reduceIte] at hS
        rw [hS]
        constructor
        · rintro (hp_dvd | ⟨hj1, hj2⟩)
          · exact hp_dvd
          · exfalso; exact hdeq (hj1.symm.trans hj2)
        · intro hp_dvd; exact Or.inl hp_dvd

end CoordinatesAndPairPeriods

section SortingAndBuckets

private lemma pairOrbitKeyLt_trans {k₁ k₂ k₃ : PairOrbitKey}
    (h12 : pairOrbitKeyLt k₁ k₂ = true) (h23 : pairOrbitKeyLt k₂ k₃ = true) :
    pairOrbitKeyLt k₁ k₃ = true := by
  rcases k₁ with ⟨a₁, b₁, c₁, d₁, e₁⟩
  rcases k₂ with ⟨a₂, b₂, c₂, d₂, e₂⟩
  rcases k₃ with ⟨a₃, b₃, c₃, d₃, e₃⟩
  simp only [pairOrbitKeyLt, ne_eq] at h12 h23 ⊢
  split_ifs at h12 h23 ⊢ <;> simp only [decide_eq_true_eq] at h12 h23 ⊢ <;> omega

private lemma mem_splitKeyAlternating_iff (xs : List (PairOrbitKey × ℕ)) (z : PairOrbitKey × ℕ) :
    z ∈ (splitKeyAlternating xs).1 ∨ z ∈ (splitKeyAlternating xs).2 ↔ z ∈ xs := by
  match xs with
  | [] => simp [splitKeyAlternating]
  | [x] => simp [splitKeyAlternating]
  | x :: y :: rest =>
    simp only [splitKeyAlternating, List.mem_cons]
    have ih := mem_splitKeyAlternating_iff rest z
    tauto

private lemma mem_mergeKeyByFst_iff (mfuel : ℕ) (xs ys : List (PairOrbitKey × ℕ))
    (z : PairOrbitKey × ℕ) :
    z ∈ mergeKeyByFst mfuel xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction mfuel generalizing xs ys with
  | zero => simp [mergeKeyByFst]
  | succ f ih =>
    cases xs with
    | nil => simp [mergeKeyByFst]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeKeyByFst]
      | cons y ys =>
        simp only [mergeKeyByFst]
        split_ifs
        · simp only [List.mem_cons]
          have h := ih xs (y :: ys)
          simp only [List.mem_cons] at h
          tauto
        · simp only [List.mem_cons]
          have h := ih (x :: xs) ys
          simp only [List.mem_cons] at h
          tauto

/-- Every element of `xs` remains present in `mergeSortKeyByFst fuel xs`. -/
lemma mem_mergeSortKeyByFst {fuel : ℕ} {xs : List (PairOrbitKey × ℕ)} {z : PairOrbitKey × ℕ}
    (hz : z ∈ xs) : z ∈ mergeSortKeyByFst fuel xs := by
  induction fuel generalizing xs with
  | zero => simpa [mergeSortKeyByFst] using hz
  | succ n ih =>
    match xs with
    | [] => simp at hz
    | [x] => simpa [mergeSortKeyByFst] using hz
    | x :: y :: rest =>
      simp only [mergeSortKeyByFst]
      rw [mem_mergeKeyByFst_iff]
      rcases (mem_splitKeyAlternating_iff (x :: y :: rest) z).mpr hz with h1 | h2
      · exact Or.inl (ih h1)
      · exact Or.inr (ih h2)

/-- In a strictly key-sorted list of `(PairOrbitKey, ℕ)` entries, equal keys force equal block
indices. -/
lemma eq_of_strictlySortedKeyByFst {xs : List (PairOrbitKey × ℕ)}
    (hsort : strictlySortedKeyByFst xs = true) {k : PairOrbitKey} {i₁ i₂ : ℕ}
    (h1 : (k, i₁) ∈ xs) (h2 : (k, i₂) ∈ xs) : i₁ = i₂ := by
  have hhead : ∀ (a : PairOrbitKey × ℕ) (tl : List (PairOrbitKey × ℕ)),
      strictlySortedKeyByFst (a :: tl) = true → ∀ b ∈ tl, pairOrbitKeyLt a.1 b.1 = true := by
    intro a tl
    induction tl generalizing a with
    | nil => intro _ _ hb; simp at hb
    | cons y rest ih =>
      intro hs b hb
      simp only [strictlySortedKeyByFst, Bool.and_eq_true] at hs
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hbrest
      · exact hs.1
      · exact pairOrbitKeyLt_trans hs.1 (ih y hs.2 b hbrest)
  induction xs with
  | nil => simp at h1
  | cons a tl ih =>
    simp only [List.mem_cons] at h1 h2
    rcases h1 with h1a | h1tl <;> rcases h2 with h2a | h2tl
    · rw [← h2a] at h1a; exact congrArg Prod.snd h1a
    · exfalso
      have hlt := hhead a tl hsort (k, i₂) h2tl
      rw [← h1a] at hlt
      simp [pairOrbitKeyLt_irrefl] at hlt
    · exfalso
      have hlt := hhead a tl hsort (k, i₁) h1tl
      rw [← h2a] at hlt
      simp [pairOrbitKeyLt_irrefl] at hlt
    · cases tl with
      | nil => simp at h1tl
      | cons b rest =>
        simp only [strictlySortedKeyByFst, Bool.and_eq_true] at hsort
        exact ih hsort.2 h1tl h2tl

/-- `listNodupBool L = true` implies `L.Nodup`. -/
lemma nodup_of_listNodupBool {L : List ℕ} (h : listNodupBool L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, ih h.2⟩

/-- Any two distinct elements of `L` appear in `listPairs L` in one of the two orders. -/
lemma mem_listPairs_of_mem {L : List ℕ} {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    (x, y) ∈ listPairs L ∨ (y, x) ∈ listPairs L := by
  induction L with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.mem_cons] at hx hy
    simp only [listPairs, List.mem_append, List.mem_map]
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · exact False.elim (hne rfl)
    · exact Or.inl (Or.inl ⟨y, hy', rfl⟩)
    · exact Or.inr (Or.inl ⟨x, hx', rfl⟩)
    · rcases ih hx' hy' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)

private lemma mem_insertKeyBucket_of_eq (k : PairOrbitKey) (item : (ℕ × ℕ) × ℕ)
    (bs : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))) :
    ∃ items, (k, items) ∈ insertKeyBucket k item bs ∧ item ∈ items := by
  induction bs with
  | nil => exact ⟨[item], by simp [insertKeyBucket], by simp⟩
  | cons b rest ih =>
    rcases b with ⟨k', items'⟩
    simp only [insertKeyBucket]
    split_ifs with h
    · have hk : k = k' := beq_iff_eq.mp h
      subst hk
      exact ⟨item :: items', by simp, by simp⟩
    · obtain ⟨items, hmem, hitem⟩ := ih
      exact ⟨items, List.mem_cons_of_mem _ hmem, hitem⟩

private lemma mem_insertKeyBucket_of_mem (k : PairOrbitKey) (item : (ℕ × ℕ) × ℕ)
    (bs : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))) {k₀ : PairOrbitKey}
    {items₀ : List ((ℕ × ℕ) × ℕ)} {x : (ℕ × ℕ) × ℕ}
    (hb : (k₀, items₀) ∈ bs) (hx : x ∈ items₀) :
    ∃ items, (k₀, items) ∈ insertKeyBucket k item bs ∧ x ∈ items := by
  induction bs with
  | nil => simp at hb
  | cons b rest ih =>
    rcases b with ⟨k', items'⟩
    simp only [List.mem_cons] at hb
    simp only [insertKeyBucket]
    split_ifs with h
    · rcases hb with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        exact ⟨item :: items₀, by simp, by simp [hx]⟩
      · exact ⟨items₀, List.mem_cons_of_mem _ htail, hx⟩
    · rcases hb with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        exact ⟨items₀, by simp, hx⟩
      · obtain ⟨items, hmem, hitem⟩ := ih htail
        exact ⟨items, List.mem_cons_of_mem _ hmem, hitem⟩

private lemma insertKeyBucket_keys_nodup (k : PairOrbitKey) (item : (ℕ × ℕ) × ℕ)
    (bs : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))) (hnd : (bs.map Prod.fst).Nodup) :
    ((insertKeyBucket k item bs).map Prod.fst).Nodup := by
  induction bs with
  | nil => simp [insertKeyBucket]
  | cons b rest ih =>
    rcases b with ⟨k', items'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [insertKeyBucket]
    split_ifs with h
    · simpa using List.nodup_cons.mpr hnd
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      have hne : k ≠ k' := fun heq ↦ h (beq_iff_eq.mpr heq)
      have hsub : ∀ (L : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))) (z : PairOrbitKey),
          z ∈ (insertKeyBucket k item L).map Prod.fst → z = k ∨ z ∈ L.map Prod.fst := by
        intro L
        induction L with
        | nil =>
          intro z hz
          simp only [insertKeyBucket, List.map_cons, List.map_nil, List.mem_singleton] at hz
          exact Or.inl hz
        | cons c tl ihtl =>
          intro z hz
          simp only [insertKeyBucket] at hz
          split_ifs at hz
          · simp only [List.map_cons, List.mem_cons] at hz
            rcases hz with rfl | htl; · exact Or.inr (by simp)
            · exact Or.inr (by simp [htl])
          · simp only [List.map_cons, List.mem_cons] at hz
            rcases hz with rfl | htl; · exact Or.inr (by simp)
            · rcases ihtl z htl with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (by simp [h2])
      rcases hsub rest k' hmem with heq | h2
      · exact hne heq.symm
      · exact hnd.1 h2

private lemma insertKeyBucket_sound {pc : List CyclicShiftComponent} {ps : List (ℕ × ℕ)}
    {u w S : ℕ} {k : PairOrbitKey} (hkp : pairOrbitKeyPer pc u w = some (k, S))
    (bs : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ)))
    (hbase : ∀ k₁ its₁, (k₁, its₁) ∈ bs → ∀ it ∈ its₁,
      pairOrbitKeyPer pc it.1.1 it.1.2 = some (k₁, it.2) ∧ it.1 ∈ ps) :
    ∀ k₁ its₁, (k₁, its₁) ∈ insertKeyBucket k ((u, w), S) bs → ∀ it ∈ its₁,
      pairOrbitKeyPer pc it.1.1 it.1.2 = some (k₁, it.2) ∧ it.1 ∈ (u, w) :: ps := by
  induction bs with
  | nil =>
    intro k₁ its₁ hb₁ it hit
    simp only [insertKeyBucket, List.mem_singleton, Prod.mk.injEq] at hb₁
    rcases hb₁ with ⟨rfl, rfl⟩
    simp only [List.mem_singleton] at hit
    subst hit
    exact ⟨hkp, by simp⟩
  | cons c ctl ihc =>
    rcases c with ⟨kc, itsc⟩
    intro k₁ its₁ hb₁ it hit
    simp only [insertKeyBucket] at hb₁
    split_ifs at hb₁ with hkeq
    · have hkk : k = kc := beq_iff_eq.mp hkeq
      simp only [List.mem_cons, Prod.mk.injEq] at hb₁
      rcases hb₁ with ⟨rfl, rfl⟩ | hmem'
      · simp only [List.mem_cons] at hit
        rcases hit with rfl | hit'
        · exact ⟨hkk ▸ hkp, by simp⟩
        · have hres := hbase k₁ itsc (by simp) it hit'
          exact ⟨hres.1, List.mem_cons_of_mem _ hres.2⟩
      · have hres := hbase k₁ its₁ (List.mem_cons_of_mem _ hmem') it hit
        exact ⟨hres.1, List.mem_cons_of_mem _ hres.2⟩
    · simp only [List.mem_cons, Prod.mk.injEq] at hb₁
      rcases hb₁ with ⟨rfl, rfl⟩ | hmem'
      · have hres := hbase k₁ its₁ (by simp) it hit
        exact ⟨hres.1, List.mem_cons_of_mem _ hres.2⟩
      · exact ihc (fun a b hab ↦ hbase a b (List.mem_cons_of_mem _ hab)) k₁ its₁ hmem' it hit

/-- Soundness and completeness of `buildKeyBuckets`: bucket keys are duplicate-free, every pair in
`ps` lies in its key's bucket, and every item stored in any bucket belongs to `ps` with the
matching `pairOrbitKeyPer`. -/
theorem buildKeyBuckets_mem {pc : List CyclicShiftComponent} {ps : List (ℕ × ℕ)}
    {bs : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))}
    (h : buildKeyBuckets pc ps = some bs) :
    (bs.map Prod.fst).Nodup ∧
    (∀ k₀ items₀, (k₀, items₀) ∈ bs → ∀ item ∈ items₀,
      pairOrbitKeyPer pc item.1.1 item.1.2 = some (k₀, item.2) ∧ item.1 ∈ ps) ∧
    (∀ p ∈ ps, ∃ k S items, pairOrbitKeyPer pc p.1 p.2 = some (k, S) ∧
      (k, items) ∈ bs ∧ (p, S) ∈ items) := by
  induction ps generalizing bs with
  | nil =>
    simp only [buildKeyBuckets, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨u, w⟩
    simp only [buildKeyBuckets] at h
    cases hkp : pairOrbitKeyPer pc u w with
    | none => simp [hkp] at h
    | some ks =>
      rcases ks with ⟨k, S⟩
      cases hrest : buildKeyBuckets pc rest with
      | none => simp [hkp, hrest] at h
      | some bs' =>
        simp only [hkp, hrest, Option.some.injEq] at h
        subst h
        obtain ⟨hnd, hsound, hall⟩ := ih hrest
        refine ⟨insertKeyBucket_keys_nodup k ((u, w), S) bs' hnd,
          insertKeyBucket_sound hkp bs' hsound, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · obtain ⟨items, hb, hit⟩ := mem_insertKeyBucket_of_eq k ((u, w), S) bs'
          exact ⟨k, S, items, hkp, hb, hit⟩
        · obtain ⟨kq, Sq, items', hkq, hb', hit'⟩ := hall q hq'
          obtain ⟨items, hb, hit⟩ := mem_insertKeyBucket_of_mem k ((u, w), S) bs' hb' hit'
          exact ⟨kq, Sq, items, hkq, hb, hit⟩

end SortingAndBuckets

end

end BlockDesign
