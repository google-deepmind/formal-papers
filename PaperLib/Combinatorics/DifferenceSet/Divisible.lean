module

public import PaperLib.Combinatorics.DifferenceSet.Defs

/-!
# Divisible Difference Sets

This module establishes the foundational definitions, `@[to_additive]` multiplicative–additive
bridges, counting identity, relations to relative and ordinary difference sets, translate and
isomorphism invariance, and non-vacuity benchmarks for **divisible difference sets** (DDSs) in
finite groups.

A subset `D` of a finite multiplicative group `G` of order `m * n` is an
`(m, n, k, l₁, l₂)`-*divisible difference set* relative to a normal subgroup `N : Subgroup G` of
order `n` if `#D = k`, every non-identity element `g ∈ N` has `mulDiffCount D D g = l₁`, and
every element `g ∉ N` has `mulDiffCount D D g = l₂`. The additive counterpart
`Finset.IsDivisibleDifferenceSet` is obtained via `@[to_additive]`.

## Main declarations

- `Finset.IsMulDivisibleDifferenceSet`, `Finset.IsDivisibleDifferenceSet`,
  `Finset.isMulDivisibleDifferenceSet_def`, `Finset.isDivisibleDifferenceSet_def`,
  `Finset.isMulDivisibleDifferenceSet_iff`, `Finset.isDivisibleDifferenceSet_iff`.
- Projections: `.normal`, `.card_group`, `.card_subgroup`, `.card`, `.pos_left`, `.pos_right`,
  `.mulDiffCount_eq_of_mem` / `.addDiffCount_eq_of_mem`,
  `.mulDiffCount_eq_of_notMem` / `.addDiffCount_eq_of_notMem`.
- Counting identity: `Finset.IsMulDivisibleDifferenceSet.counting_eq`,
  `Finset.IsDivisibleDifferenceSet.counting_eq`.
- Special cases and equivalences:
  `Finset.isMulDivisibleDifferenceSet_zero_iff_isMulRelativeDifferenceSet`,
  `Finset.isDivisibleDifferenceSet_zero_iff_isRelativeDifferenceSet`,
  `Finset.isMulDivisibleDifferenceSet_same_iff_isMulDifferenceSet`,
  `Finset.isDivisibleDifferenceSet_same_iff_isDifferenceSet`,
  `Finset.isMulDivisibleDifferenceSet_bot_iff_isMulDifferenceSet`,
  `Finset.isDivisibleDifferenceSet_bot_iff_isDifferenceSet`.
- Translate invariance and group-isomorphism bridges:
  `Finset.IsMulDivisibleDifferenceSet.image_mul_right`,
  `Finset.IsDivisibleDifferenceSet.image_add_right`,
  `MulEquiv.isMulDivisibleDifferenceSet_map_iff`,
  `AddEquiv.isDivisibleDifferenceSet_map_iff`,
  `Finset.isMulDivisibleDifferenceSet_map_ofAdd_iff`,
  `Finset.isDivisibleDifferenceSet_map_ofMul_iff`.
- Non-vacuity benchmarks:
  `Finset.isDivisibleDifferenceSet_zmod_four`,
  `Finset.isMulDivisibleDifferenceSet_zmod_four`,
  `Finset.isDivisibleDifferenceSet_singular_zmod_four`,
  `Finset.isMulDivisibleDifferenceSet_singular_zmod_four`,
  `Finset.not_isDivisibleDifferenceSet_zmod_four`.

## References

- D. Jungnickel, *On automorphism groups of divisible designs*, Canad. J. Math. 34 (1982),
  257–297.
- T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, 2nd ed., Cambridge University Press
  (1999), Chapter VI.
* Marco Buratti, Dieter Jungnickel, *Partitioned difference families: the storm has not yet
  passed*, arXiv:2103.00646 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section DivisibleDifferenceSet

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A subset `D` of a finite multiplicative group `G` is an `(m, n, k, l₁, l₂)`-*divisible
difference set* relative to a normal subgroup `N : Subgroup G` if `N.Normal`,
`Fintype.card G = m * n`, `Nat.card N = n`, `#D = k`, every non-identity `g ∈ N` has
`mulDiffCount D D g = l₁`, and every `g ∉ N` has `mulDiffCount D D g = l₂`. -/
@[to_additive IsDivisibleDifferenceSet
/-- A subset `D` of a finite additive group `G` is an `(m, n, k, l₁, l₂)`-*divisible difference
set* relative to a normal subgroup `N : AddSubgroup G` if `N.Normal`, `Fintype.card G = m * n`,
`Nat.card N = n`, `#D = k`, every nonzero `g ∈ N` has `addDiffCount D D g = l₁`, and every
`g ∉ N` has `addDiffCount D D g = l₂`. -/]
def IsMulDivisibleDifferenceSet (m n k l₁ l₂ : ℕ) (D : Finset G) (N : Subgroup G) : Prop :=
  N.Normal ∧ Fintype.card G = m * n ∧ Nat.card N = n ∧ #D = k ∧
    ∀ g : G, g ≠ 1 → (g ∈ N → mulDiffCount D D g = l₁) ∧ (g ∉ N → mulDiffCount D D g = l₂)

/-- Definitional unfolding of `Finset.IsMulDivisibleDifferenceSet`. -/
@[to_additive isDivisibleDifferenceSet_def
/-- Definitional unfolding of `Finset.IsDivisibleDifferenceSet`. -/]
lemma isMulDivisibleDifferenceSet_def (m n k l₁ l₂ : ℕ) (D : Finset G) (N : Subgroup G) :
    D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N =
      (N.Normal ∧ Fintype.card G = m * n ∧ Nat.card N = n ∧ #D = k ∧
        ∀ g : G, g ≠ 1 →
          (g ∈ N → mulDiffCount D D g = l₁) ∧ (g ∉ N → mulDiffCount D D g = l₂)) := by
  rfl

/-- Equivalence characterization of `Finset.IsMulDivisibleDifferenceSet`. -/
@[to_additive isDivisibleDifferenceSet_iff
/-- Equivalence characterization of `Finset.IsDivisibleDifferenceSet`. -/]
lemma isMulDivisibleDifferenceSet_iff {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G} :
    D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N ↔
      N.Normal ∧ Fintype.card G = m * n ∧ Nat.card N = n ∧ #D = k ∧
        ∀ g : G, g ≠ 1 →
          (g ∈ N → mulDiffCount D D g = l₁) ∧ (g ∉ N → mulDiffCount D D g = l₂) := by
  rfl

/-- The distinguished subgroup `N` of a divisible difference set is normal. -/
@[to_additive
/-- The distinguished subgroup `N` of an additive divisible difference set is normal. -/]
lemma IsMulDivisibleDifferenceSet.normal {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) : N.Normal :=
  hD.1

/-- The ambient group of an `(m, n, k, l₁, l₂)`-divisible difference set has order `m * n`. -/
@[to_additive
/-- The ambient group of an additive `(m, n, k, l₁, l₂)`-divisible difference set has order
`m * n`. -/]
lemma IsMulDivisibleDifferenceSet.card_group {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) : Fintype.card G = m * n :=
  hD.2.1

/-- The distinguished subgroup of an `(m, n, k, l₁, l₂)`-divisible difference set has order `n`. -/
@[to_additive
/-- The distinguished subgroup of an additive `(m, n, k, l₁, l₂)`-divisible difference set has
order `n`. -/]
lemma IsMulDivisibleDifferenceSet.card_subgroup {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) : Nat.card N = n :=
  hD.2.2.1

/-- An `(m, n, k, l₁, l₂)`-divisible difference set has cardinality `k`. -/
@[to_additive
/-- An additive `(m, n, k, l₁, l₂)`-divisible difference set has cardinality `k`. -/]
lemma IsMulDivisibleDifferenceSet.card {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) : #D = k :=
  hD.2.2.2.1

/-- The index parameter `m` of an `(m, n, k, l₁, l₂)`-divisible difference set is positive. -/
@[to_additive
/-- The index parameter `m` of an additive `(m, n, k, l₁, l₂)`-divisible difference set is
positive. -/]
lemma IsMulDivisibleDifferenceSet.pos_left {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) : 0 < m :=
  Nat.pos_of_mul_pos_right (hD.card_group ▸ Fintype.card_pos)

/-- The subgroup-order parameter `n` of an `(m, n, k, l₁, l₂)`-divisible difference set is
positive. -/
@[to_additive
/-- The subgroup-order parameter `n` of an additive `(m, n, k, l₁, l₂)`-divisible difference set
is positive. -/]
lemma IsMulDivisibleDifferenceSet.pos_right {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) : 0 < n :=
  Nat.pos_of_mul_pos_left (hD.card_group ▸ Fintype.card_pos)

/-- Every non-identity element `g ∈ N` has difference multiplicity `l₁` in `D`. -/
@[to_additive
/-- Every nonzero element `g ∈ N` has additive difference multiplicity `l₁` in `D`. -/]
lemma IsMulDivisibleDifferenceSet.mulDiffCount_eq_of_mem {m n k l₁ l₂ : ℕ} {D : Finset G}
    {N : Subgroup G} (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) {g : G} (hg1 : g ≠ 1)
    (hgN : g ∈ N) : mulDiffCount D D g = l₁ :=
  (hD.2.2.2.2 g hg1).1 hgN

/-- Every element `g ∉ N` has difference multiplicity `l₂` in `D`. -/
@[to_additive
/-- Every element `g ∉ N` has additive difference multiplicity `l₂` in `D`. -/]
lemma IsMulDivisibleDifferenceSet.mulDiffCount_eq_of_notMem {m n k l₁ l₂ : ℕ} {D : Finset G}
    {N : Subgroup G} (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) {g : G} (hgN : g ∉ N) :
    mulDiffCount D D g = l₂ :=
  (hD.2.2.2.2 g (fun h ↦ hgN (h ▸ N.one_mem))).2 hgN

/-- Fundamental counting identity for an `(m, n, k, l₁, l₂)`-divisible difference set:
`k * (k - 1) = (n - 1) * l₁ + (m - 1) * n * l₂`. -/
@[to_additive
/-- Fundamental counting identity for an additive `(m, n, k, l₁, l₂)`-divisible difference set:
`k * (k - 1) = (n - 1) * l₁ + (m - 1) * n * l₂`. -/]
theorem IsMulDivisibleDifferenceSet.counting_eq {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G}
    (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) :
    k * (k - 1) = (n - 1) * l₁ + (m - 1) * n * l₂ := by
  classical
  let Nfin : Finset G := univ.filter (· ∈ N)
  have hNcard : #Nfin = n := by
    rw [← hD.card_subgroup, Nat.card_eq_fintype_card]
    simpa [Nfin] using (Fintype.card_subtype (fun x : G ↦ x ∈ N)).symm
  have hsub : Nfin.erase 1 ⊆ (univ : Finset G).erase 1 := erase_subset_erase 1 (filter_subset _ _)
  have h1N : (1 : G) ∈ Nfin := mem_filter.mpr ⟨mem_univ 1, N.one_mem⟩
  have hsplit := sum_sdiff hsub (f := fun g ↦ mulDiffCount D D g)
  have hNsum : ∑ g ∈ Nfin.erase 1, mulDiffCount D D g = (n - 1) * l₁ := by
    rw [sum_congr rfl fun g hg ↦
      hD.mulDiffCount_eq_of_mem (mem_erase.mp hg).1 (mem_filter.mp (mem_erase.mp hg).2).2,
      sum_const, card_erase_of_mem h1N, hNcard, smul_eq_mul]
  have hCcard : #((univ : Finset G).erase 1 \ Nfin.erase 1) = (m - 1) * n := by
    have hn : 1 ≤ n := hD.pos_right
    have hmn : n ≤ m * n := Nat.le_mul_of_pos_left n hD.pos_left
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ 1), card_erase_of_mem h1N,
      card_univ, hD.card_group, hNcard, Nat.mul_sub_right_distrib, one_mul]
    omega
  have hCsum : ∑ g ∈ (univ : Finset G).erase 1 \ Nfin.erase 1, mulDiffCount D D g =
      (m - 1) * n * l₂ := by
    rw [sum_congr rfl fun g hg ↦ ?_, sum_const, hCcard, smul_eq_mul]
    rw [mem_sdiff, mem_erase, mem_erase] at hg
    exact hD.mulDiffCount_eq_of_notMem fun h ↦ hg.2 ⟨hg.1.1, mem_filter.mpr ⟨mem_univ g, h⟩⟩
  rw [sum_mulDiffCount_erase_one D, hD.card] at hsplit
  rw [← hsplit, hNsum, hCsum, add_comm]

/-- For a normal subgroup `N`, an `(m, n, k, 0, l₂)`-divisible difference set relative to `N` is
the same as an `(m, n, k, l₂)`-relative difference set relative to `N`. -/
@[to_additive isDivisibleDifferenceSet_zero_iff_isRelativeDifferenceSet
/-- For a normal subgroup `N`, an additive `(m, n, k, 0, l₂)`-divisible difference set relative
to `N` is the same as an additive `(m, n, k, l₂)`-relative difference set relative to `N`. -/]
theorem isMulDivisibleDifferenceSet_zero_iff_isMulRelativeDifferenceSet {m n k l₂ : ℕ}
    {D : Finset G} {N : Subgroup G} (hN : N.Normal) :
    D.IsMulDivisibleDifferenceSet m n k 0 l₂ N ↔ D.IsMulRelativeDifferenceSet m n k l₂ N := by
  simp only [isMulDivisibleDifferenceSet_iff, isMulRelativeDifferenceSet_iff, hN, true_and]

/-- Given a normal subgroup `N` of order `n` in a group `G` of order `m * n`, an
`(m, n, k, l, l)`-divisible difference set relative to `N` is equivalent to an
`(m * n, k, l)`-difference set. -/
theorem isMulDivisibleDifferenceSet_same_iff_isMulDifferenceSet {m n k l : ℕ} {D : Finset G}
    {N : Subgroup G} (hN : N.Normal) (hG : Fintype.card G = m * n) (hNcard : Nat.card N = n) :
    D.IsMulDivisibleDifferenceSet m n k l l N ↔ D.IsMulDifferenceSet (m * n) k l := by
  simp only [isMulDivisibleDifferenceSet_iff, isMulDifferenceSet_iff, hN, hG, hNcard, true_and]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun g hg ↦ ?_⟩
    by_cases hgN : g ∈ N
    · exact (h g hg).1 hgN
    · exact (h g hg).2 hgN
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun g hg ↦ ⟨fun _ ↦ h g hg, fun _ ↦ h g hg⟩⟩

/-- Given a normal subgroup `N` of order `n` in an additive group `H` of order `m * n`, an
additive `(m, n, k, l, l)`-divisible difference set relative to `N` is equivalent to an additive
`(m * n, k, l)`-difference set. -/
theorem isDivisibleDifferenceSet_same_iff_isDifferenceSet {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {m n k l : ℕ} {D : Finset H} {N : AddSubgroup H} (hN : N.Normal)
    (hH : Fintype.card H = m * n) (hNcard : Nat.card N = n) :
    D.IsDivisibleDifferenceSet m n k l l N ↔ D.IsDifferenceSet (m * n) k l := by
  simp only [isDivisibleDifferenceSet_iff, isDifferenceSet_iff_addDiffCount, hN, hH, hNcard,
    true_and]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun g hg ↦ ?_⟩
    by_cases hgN : g ∈ N
    · exact (h g hg).1 hgN
    · exact (h g hg).2 hgN
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun g hg ↦ ⟨fun _ ↦ h g hg, fun _ ↦ h g hg⟩⟩

/-- Relative to the trivial subgroup `⊥`, an `(m, 1, k, l₁, l₂)`-divisible difference set is
equivalent to an `(m, k, l₂)`-difference set (independently of `l₁`). -/
theorem isMulDivisibleDifferenceSet_bot_iff_isMulDifferenceSet {m k l₁ l₂ : ℕ} {D : Finset G} :
    D.IsMulDivisibleDifferenceSet m 1 k l₁ l₂ ⊥ ↔ D.IsMulDifferenceSet m k l₂ := by
  have hnorm : (⊥ : Subgroup G).Normal := inferInstance
  have hbot : Nat.card (⊥ : Subgroup G) = 1 := Nat.card_unique
  rw [isMulDivisibleDifferenceSet_iff, isMulDifferenceSet_iff, hbot]
  simp only [hnorm, mul_one, true_and, Subgroup.mem_bot]
  constructor
  · rintro ⟨hm, hk, h⟩
    exact ⟨hm, hk, fun g hg ↦ (h g hg).2 hg⟩
  · rintro ⟨hm, hk, h⟩
    exact ⟨hm, hk, fun g hg ↦ ⟨fun h1 ↦ absurd h1 hg, fun _ ↦ h g hg⟩⟩

/-- Relative to the trivial subgroup `⊥`, an additive `(m, 1, k, l₁, l₂)`-divisible difference
set is equivalent to an additive `(m, k, l₂)`-difference set (independently of `l₁`). -/
theorem isDivisibleDifferenceSet_bot_iff_isDifferenceSet {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {m k l₁ l₂ : ℕ} {D : Finset H} :
    D.IsDivisibleDifferenceSet m 1 k l₁ l₂ ⊥ ↔ D.IsDifferenceSet m k l₂ := by
  have hnorm : (⊥ : AddSubgroup H).Normal := inferInstance
  have hbot : Nat.card (⊥ : AddSubgroup H) = 1 := Nat.card_unique
  rw [isDivisibleDifferenceSet_iff, isDifferenceSet_iff_addDiffCount, hbot]
  simp only [hnorm, mul_one, true_and, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨hm, hk, h⟩
    exact ⟨hm, hk, fun g hg ↦ (h g hg).2 hg⟩
  · rintro ⟨hm, hk, h⟩
    exact ⟨hm, hk, fun g hg ↦ ⟨fun h0 ↦ absurd h0 hg, fun _ ↦ h g hg⟩⟩

/-- Right translation preserves divisible difference sets. -/
@[to_additive
/-- Right translation preserves additive divisible difference sets. -/]
theorem IsMulDivisibleDifferenceSet.image_mul_right {m n k l₁ l₂ : ℕ} {D : Finset G}
    {N : Subgroup G} (hD : D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N) (g : G) :
    (D.image (· * g)).IsMulDivisibleDifferenceSet m n k l₁ l₂ N := by
  refine ⟨hD.normal, hD.card_group, hD.card_subgroup, ?_, fun d hd ↦ ?_⟩
  · rw [card_image_of_injective D (mul_left_injective g), hD.card]
  · simp only [mulDiffCount_image_mul_right]
    exact ⟨fun hdN ↦ hD.mulDiffCount_eq_of_mem hd hdN, fun hdN ↦ hD.mulDiffCount_eq_of_notMem hdN⟩

omit [Fintype G] [DecidableEq G] in
@[to_additive]
private lemma normal_map_mulEquiv_iff {H : Type*} [Group H] (e : G ≃* H) (N : Subgroup G) :
    (N.map e.toMonoidHom).Normal ↔ N.Normal := by
  constructor
  · intro hN
    refine ⟨fun x hx g ↦ ?_⟩
    have hmem : e g * e x * (e g)⁻¹ ∈ N.map e.toMonoidHom :=
      hN.conj_mem (e x) (Subgroup.mem_map_of_mem e.toMonoidHom hx) (e g)
    rcases Subgroup.mem_map.mp hmem with ⟨y, hy, hye⟩
    have hyx : y = g * x * g⁻¹ := e.injective (by simpa using hye)
    exact hyx ▸ hy
  · intro hN
    refine ⟨fun x hx h ↦ ?_⟩
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    refine Subgroup.mem_map.mpr ⟨e.symm h * y * (e.symm h)⁻¹, hN.conj_mem y hy (e.symm h), ?_⟩
    simp

/-- Transporting across `e : G ≃* H` preserves and reflects
`Finset.IsMulDivisibleDifferenceSet`. -/
@[to_additive AddEquiv.isDivisibleDifferenceSet_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects
`Finset.IsDivisibleDifferenceSet`. -/]
theorem _root_.MulEquiv.isMulDivisibleDifferenceSet_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G} :
    (D.map e.toEmbedding).IsMulDivisibleDifferenceSet m n k l₁ l₂ (N.map e.toMonoidHom) ↔
      D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hNcard : Nat.card (N.map e.toMonoidHom) = Nat.card N :=
    Nat.card_congr (e.subgroupMap N).symm.toEquiv
  simp only [isMulDivisibleDifferenceSet_iff, normal_map_mulEquiv_iff, hcard, hNcard, card_map]
  constructor
  · rintro ⟨hnorm, hmn, hn, hk, hdiff⟩
    refine ⟨hnorm, hmn, hn, hk, fun g hg ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
    · rw [← mulDiffCount_map_mulEquiv e D D g]
      exact (hdiff (e g) (by simpa using hg)).1 (Subgroup.mem_map_of_mem e.toMonoidHom hgN)
    · rw [← mulDiffCount_map_mulEquiv e D D g]
      exact (hdiff (e g) (by simpa using hg)).2 (by simpa using hgN)
  · rintro ⟨hnorm, hmn, hn, hk, hdiff⟩
    refine ⟨hnorm, hmn, hn, hk, fun g' hg' ↦ ⟨fun hgN' ↦ ?_, fun hgN' ↦ ?_⟩⟩
    · have heg : e.symm g' ≠ 1 := by simpa using hg'
      have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hmem : e.symm g' ∈ N := by
        rcases Subgroup.mem_map.mp hgN' with ⟨x, hx, hxe⟩
        have hxeq : x = e.symm g' := e.injective (by simpa using hxe)
        exact hxeq ▸ hx
      rw [heq, mulDiffCount_map_mulEquiv]
      exact (hdiff (e.symm g') heg).1 hmem
    · have heg : e.symm g' ≠ 1 := by simpa using hg'
      have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hnmem : e.symm g' ∉ N := fun hx ↦
        hgN' (e.apply_symm_apply g' ▸ Subgroup.mem_map_of_mem e.toMonoidHom hx)
      rw [heq, mulDiffCount_map_mulEquiv]
      exact (hdiff (e.symm g') heg).2 hnmem

private lemma normal_toSubgroup_iff {H : Type*} [AddGroup H] (N : AddSubgroup H) :
    N.toSubgroup.Normal ↔ N.Normal := by
  constructor
  · intro hN
    refine ⟨fun x hx g ↦ ?_⟩
    exact hN.conj_mem (Multiplicative.ofAdd x) hx (Multiplicative.ofAdd g)
  · intro hN
    refine ⟨fun x hx g ↦ ?_⟩
    exact hN.conj_mem (Multiplicative.toAdd x) hx (Multiplicative.toAdd g)

omit [Fintype G] [DecidableEq G] in
private lemma normal_toAddSubgroup_iff (N : Subgroup G) :
    N.toAddSubgroup.Normal ↔ N.Normal := by
  constructor
  · intro hN
    refine ⟨fun x hx g ↦ ?_⟩
    exact hN.conj_mem (Additive.ofMul x) hx (Additive.ofMul g)
  · intro hN
    refine ⟨fun x hx g ↦ ?_⟩
    exact hN.conj_mem (Additive.toMul x) hx (Additive.toMul g)

/-- Passing from `H` to `Multiplicative H` preserves and reflects divisible difference sets. -/
theorem isMulDivisibleDifferenceSet_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {m n k l₁ l₂ : ℕ} {D : Finset H} {N : AddSubgroup H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsMulDivisibleDifferenceSet m n k l₁ l₂
      N.toSubgroup ↔ D.IsDivisibleDifferenceSet m n k l₁ l₂ N := by
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    (Fintype.card_congr Multiplicative.ofAdd).symm
  have hNcard : Nat.card N.toSubgroup = Nat.card N := rfl
  simp only [isMulDivisibleDifferenceSet_iff, isDivisibleDifferenceSet_iff, normal_toSubgroup_iff,
    hcard, hNcard, card_map]
  constructor
  · rintro ⟨hnorm, hmn, hn, hk, hdiff⟩
    refine ⟨hnorm, hmn, hn, hk, fun g hg ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
    · rw [← mulDiffCount_map_ofAdd D D g]
      exact (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).1 hgN
    · rw [← mulDiffCount_map_ofAdd D D g]
      exact (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).2 hgN
  · rintro ⟨hnorm, hmn, hn, hk, hdiff⟩
    refine ⟨hnorm, hmn, hn, hk, fun g hg ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
    · have hg0 : Multiplicative.toAdd g ≠ 0 := by simpa using hg
      have h1 := (hdiff (Multiplicative.toAdd g) hg0).1 hgN
      rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd g)] at h1
    · have hg0 : Multiplicative.toAdd g ≠ 0 := by simpa using hg
      have h1 := (hdiff (Multiplicative.toAdd g) hg0).2 hgN
      rwa [← mulDiffCount_map_ofAdd D D (Multiplicative.toAdd g)] at h1

/-- Passing from `G` to `Additive G` preserves and reflects divisible difference sets. -/
theorem isDivisibleDifferenceSet_map_ofMul_iff {m n k l₁ l₂ : ℕ} {D : Finset G} {N : Subgroup G} :
    (D.map Additive.ofMul.toEmbedding).IsDivisibleDifferenceSet m n k l₁ l₂ N.toAddSubgroup ↔
      D.IsMulDivisibleDifferenceSet m n k l₁ l₂ N := by
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr Additive.ofMul.symm
  have hNcard : Nat.card N.toAddSubgroup = Nat.card N := rfl
  simp only [isDivisibleDifferenceSet_iff, isMulDivisibleDifferenceSet_iff,
    normal_toAddSubgroup_iff, hcard, hNcard, card_map]
  constructor
  · rintro ⟨hnorm, hmn, hn, hk, hdiff⟩
    refine ⟨hnorm, hmn, hn, hk, fun g hg ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
    · rw [← addDiffCount_map_ofMul D D g]
      exact (hdiff (Additive.ofMul g) (by simpa using hg)).1 hgN
    · rw [← addDiffCount_map_ofMul D D g]
      exact (hdiff (Additive.ofMul g) (by simpa using hg)).2 hgN
  · rintro ⟨hnorm, hmn, hn, hk, hdiff⟩
    refine ⟨hnorm, hmn, hn, hk, fun g hg ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
    · have hg1 : Additive.toMul g ≠ 1 := by simpa using hg
      have h1 := (hdiff (Additive.toMul g) hg1).1 hgN
      rwa [← addDiffCount_map_ofMul D D (Additive.toMul g)] at h1
    · have hg1 : Additive.toMul g ≠ 1 := by simpa using hg
      have h1 := (hdiff (Additive.toMul g) hg1).2 hgN
      rwa [← addDiffCount_map_ofMul D D (Additive.toMul g)] at h1

end DivisibleDifferenceSet

section Benchmarks

private lemma mem_zmultiples_two_zmod_four (x : ZMod 4) :
    x ∈ AddSubgroup.zmultiples (2 : ZMod 4) ↔ x = 0 ∨ x = 2 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have heq : k • (2 : ZMod 4) = (k % 2) • (2 : ZMod 4) := by
      have h2 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
      have hk : (k / 2) * 2 + k % 2 = k := Int.ediv_mul_add_emod k 2
      calc
        k • (2 : ZMod 4) = ((k / 2) * 2 + k % 2) • (2 : ZMod 4) := by rw [hk]
        _ = (k / 2) • ((2 : ℤ) • (2 : ZMod 4)) + (k % 2) • (2 : ZMod 4) := by
          rw [add_smul, mul_smul]
        _ = (k % 2) • (2 : ZMod 4) := by rw [h2, smul_zero, zero_add]
    rw [heq]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- Positive non-singular DDS witness: `{0, 1} ⊆ ZMod 4` is a `(2, 2, 2, 0, 1)`-divisible
difference set relative to `2 • ZMod 4`. -/
theorem isDivisibleDifferenceSet_zmod_four :
    ({0, 1} : Finset (ZMod 4)).IsDivisibleDifferenceSet 2 2 2 0 1
      (AddSubgroup.zmultiples (2 : ZMod 4)) :=
  (isDivisibleDifferenceSet_zero_iff_isRelativeDifferenceSet inferInstance).mpr
    isRelativeDifferenceSet_zmod_four

/-- Multiplicative non-singular DDS witness on `Multiplicative (ZMod 4)`. -/
theorem isMulDivisibleDifferenceSet_zmod_four :
    (({0, 1} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding).IsMulDivisibleDifferenceSet
      2 2 2 0 1 (AddSubgroup.zmultiples (2 : ZMod 4)).toSubgroup :=
  isMulDivisibleDifferenceSet_map_ofAdd_iff.mpr isDivisibleDifferenceSet_zmod_four

/-- Positive singular DDS witness: `{0, 2} ⊆ ZMod 4` is a `(2, 2, 2, 2, 0)`-divisible difference
set relative to `2 • ZMod 4`. -/
theorem isDivisibleDifferenceSet_singular_zmod_four :
    ({0, 2} : Finset (ZMod 4)).IsDivisibleDifferenceSet 2 2 2 2 0
      (AddSubgroup.zmultiples (2 : ZMod 4)) := by
  have hNcard : Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2 := by
    rw [Nat.card_zmultiples, addOrderOf_eq_iff (by decide)]; decide
  refine ⟨inferInstance, by rw [ZMod.card 4], hNcard, by decide, fun g hg ↦ ?_⟩
  fin_cases g
  · exact False.elim (hg rfl)
  · refine ⟨fun h ↦ False.elim ?_, fun _ ↦ by decide⟩
    rcases (mem_zmultiples_two_zmod_four 1).mp h with h0 | h0 <;> exact absurd h0 (by decide)
  · refine ⟨fun _ ↦ by decide, fun h ↦ False.elim (h ((mem_zmultiples_two_zmod_four 2).mpr
      (Or.inr rfl)))⟩
  · refine ⟨fun h ↦ False.elim ?_, fun _ ↦ by decide⟩
    rcases (mem_zmultiples_two_zmod_four 3).mp h with h0 | h0 <;> exact absurd h0 (by decide)

/-- Multiplicative singular DDS witness on `Multiplicative (ZMod 4)`. -/
theorem isMulDivisibleDifferenceSet_singular_zmod_four :
    (({0, 2} : Finset (ZMod 4)).map Multiplicative.ofAdd.toEmbedding).IsMulDivisibleDifferenceSet
      2 2 2 2 0 (AddSubgroup.zmultiples (2 : ZMod 4)).toSubgroup :=
  isMulDivisibleDifferenceSet_map_ofAdd_iff.mpr isDivisibleDifferenceSet_singular_zmod_four

/-- Negative DDS witness: `{0, 1} ⊆ ZMod 4` is not a `(2, 2, 2, 1, 1)`-divisible difference set
relative to `2 • ZMod 4`. -/
theorem not_isDivisibleDifferenceSet_zmod_four :
    ¬ ({0, 1} : Finset (ZMod 4)).IsDivisibleDifferenceSet 2 2 2 1 1
      (AddSubgroup.zmultiples (2 : ZMod 4)) := by
  intro h
  have hc := h.counting_eq
  omega

end Benchmarks

end Finset
