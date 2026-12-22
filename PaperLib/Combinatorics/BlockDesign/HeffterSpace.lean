module

public import PaperLib.Combinatorics.BlockDesign.AdditiveDesign
public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

/-!
# Half-Sets, Resolvable Spaces, and Heffter Spaces

Canonical combinatorial structures for half-sets of additive commutative groups
(`BlockDesign.IsGroupHalfSet`), integer interval half-sets (`BlockDesign.IsIntHalfSet`),
resolvable $(v, k; r)$ spaces (`BlockDesign.IsResolvableSpace`), and $(v, k; r)$ Heffter spaces
over abelian groups (`BlockDesign.IsHeffterSpace`).

We establish cardinality and parity laws for half-sets, the canonical embedding of an integer
half-set of $[-v, v]$ into $\mathbb{Z}/(2v+1)\mathbb{Z}$, bridges from
`BlockDesign.IsResolvableSpace` to `Finpartition`, `BlockDesign.IsParallelClass`,
`BlockDesign.IsResolution`, `Configuration.PartialLinear`, and `Configuration.IsTactical`, the
$k = 1$ uniqueness and existence characterization, the parameter inequality $k^2 \le v$ for
$r \ge 2$, the additivity bridge from `BlockDesign.IsHeffterSpace` to
`Finset.IsAdditiveDesign`, and the block-size bound $k \ge 3$.

## Main declarations

- `BlockDesign.IsGroupHalfSet`: half-sets of an additive commutative group `G` (`G \ {0}`
  partitioned into `V` and `-V`), finiteness `Fintype.card G = 2 * #V + 1`, and `3 ≤ #B` for
  nonempty zero-sum subsets `B ⊆ V`.
- `BlockDesign.IsIntHalfSet`: integer half-sets of $[-v, v]$, `#V = v`, absolute-value coverage
  of $[1, v]$, parity law `Even (∑ x ∈ V, x) ↔ 4 ∣ v ∨ v % 4 = 3`, and canonical embedding into
  `ZMod (2 * v + 1)`.
- `BlockDesign.IsResolvableSpace`: indexed $(v, k; r)$ resolvable space on `V : Finset α`,
  `Finpartition`/`IsParallelClass`/`IsResolution`/`Configuration.PartialLinear`/
  `Configuration.IsTactical` bridges, $k = 1$ existence and uniqueness, $k^2 \le v$ for $r \ge 2$,
  and transport along injective maps and equivalences.
- `BlockDesign.IsHeffterSpace`: $(v, k; r)$ Heffter spaces over abelian groups `G`, bridge to
  `Finset.IsAdditiveDesign`, $3 \le k$, transport along `AddEquiv`, and concrete `(3, 3; 1)`
  witness over `ZMod 7`.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Half-Sets of Abelian Groups -/

section GroupHalfSets

variable {G : Type*} [AddCommGroup G]

/-- A finite subset `V : Finset G` of an additive commutative group `G` is a *half-set*
(`BlockDesign.IsGroupHalfSet`) if `V` and `-V` partition `G \ {0}`. -/
def IsGroupHalfSet (V : Finset G) : Prop :=
  (0 : G) ∉ V ∧ (∀ x ∈ V, -x ∉ V) ∧ ∀ x : G, x ≠ 0 → x ∈ V ∨ -x ∈ V

/-- Definitional unfolding of `BlockDesign.IsGroupHalfSet`. -/
lemma isGroupHalfSet_def (V : Finset G) :
    IsGroupHalfSet V ↔ (0 : G) ∉ V ∧ (∀ x ∈ V, -x ∉ V) ∧ ∀ x : G, x ≠ 0 → x ∈ V ∨ -x ∈ V :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsGroupHalfSet`. -/
@[simp, grind =]
lemma isGroupHalfSet_iff {V : Finset G} :
    IsGroupHalfSet V ↔ (0 : G) ∉ V ∧ (∀ x ∈ V, -x ∉ V) ∧ ∀ x : G, x ≠ 0 → x ∈ V ∨ -x ∈ V :=
  Iff.rfl

/-- Disjointness characterization of `BlockDesign.IsGroupHalfSet` using `Finset.image`. -/
lemma isGroupHalfSet_iff_disjoint [DecidableEq G] {V : Finset G} :
    IsGroupHalfSet V ↔
      (0 : G) ∉ V ∧ Disjoint V (V.image (-·)) ∧ ∀ x : G, x ≠ 0 → x ∈ V ∨ -x ∈ V := by
  rw [isGroupHalfSet_def]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [disjoint_left]
  refine ⟨fun h x hx hximg ↦ ?_, fun h x hx hneg ↦ ?_⟩
  · rcases mem_image.mp hximg with ⟨y, hy, hyx⟩
    exact h y hy (by simpa [hyx] using hx)
  · exact h hneg (mem_image.mpr ⟨x, hx, rfl⟩)

/-- Zero never belongs to a group half-set. -/
lemma IsGroupHalfSet.zero_notMem {V : Finset G} (hV : IsGroupHalfSet V) : (0 : G) ∉ V :=
  hV.1

/-- If `x` lies in a group half-set `V`, then `-x ∉ V`. -/
lemma IsGroupHalfSet.neg_notMem {V : Finset G} (hV : IsGroupHalfSet V) {x : G} (hx : x ∈ V) :
    -x ∉ V :=
  hV.2.1 x hx

/-- Every nonzero element `x` of `G` satisfies `x ∈ V ∨ -x ∈ V` for a half-set `V`. -/
lemma IsGroupHalfSet.mem_or_neg_mem {V : Finset G} (hV : IsGroupHalfSet V) {x : G} (hx : x ≠ 0) :
    x ∈ V ∨ -x ∈ V :=
  hV.2.2 x hx

/-- Every abelian group admitting a finite half-set is finite. -/
lemma IsGroupHalfSet.finite_ground {V : Finset G} (hV : IsGroupHalfSet V) : Finite G := by
  classical
  have huniv : (Set.univ : Set G) ⊆ ((insert (0 : G) (V ∪ V.image (-·)) : Finset G) : Set G) := by
    intro x _
    rcases eq_or_ne x 0 with rfl | hx0
    · exact mem_coe.mpr (mem_insert_self 0 _)
    · rcases hV.mem_or_neg_mem hx0 with hx | hnx
      · exact mem_coe.mpr (mem_insert_of_mem (mem_union_left _ hx))
      · refine mem_coe.mpr (mem_insert_of_mem (mem_union_right _ ?_))
        exact mem_image.mpr ⟨-x, hnx, neg_neg x⟩
  exact Set.finite_univ_iff.mp ((Finset.finite_toSet _).subset huniv)

/-- A finite abelian group admitting a half-set `V` has cardinality `2 * #V + 1`. -/
theorem IsGroupHalfSet.card_ground [Fintype G] {V : Finset G} (hV : IsGroupHalfSet V) :
    Fintype.card G = 2 * #V + 1 := by
  classical
  have hneg : #(V.image (-·)) = #V := card_image_of_injective V neg_injective
  have hdisj : Disjoint V (V.image (-·)) := (isGroupHalfSet_iff_disjoint.mp hV).2.1
  have h0_notMem : (0 : G) ∉ V ∪ V.image (-·) := by
    rw [mem_union, not_or]
    refine ⟨hV.zero_notMem, ?_⟩
    rintro h
    rcases mem_image.mp h with ⟨y, hy, hy0⟩
    exact hV.zero_notMem (by simpa [neg_eq_zero.mp hy0] using hy)
  have huniv : insert (0 : G) (V ∪ V.image (-·)) = (univ : Finset G) := by
    ext x
    simp only [mem_insert, mem_union, mem_image, mem_univ, iff_true]
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · exact Or.inr ((hV.mem_or_neg_mem hx0).imp id fun h ↦ ⟨-x, h, neg_neg x⟩)
  calc
    Fintype.card G = #(univ : Finset G) := card_univ.symm
    _ = #(insert (0 : G) (V ∪ V.image (-·))) := by rw [huniv]
    _ = #(V ∪ V.image (-·)) + 1 := card_insert_of_notMem h0_notMem
    _ = #V + #(V.image (-·)) + 1 := by rw [card_union_of_disjoint hdisj]
    _ = 2 * #V + 1 := by rw [hneg]; ring

/-- The negation `-V` of a group half-set `V` is again a group half-set. -/
lemma IsGroupHalfSet.neg_image [DecidableEq G] {V : Finset G} (hV : IsGroupHalfSet V) :
    IsGroupHalfSet (V.image (-·)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro h0
    rcases mem_image.mp h0 with ⟨y, hy, hy0⟩
    exact hV.zero_notMem (neg_eq_zero.mp hy0 ▸ hy)
  · intro x hx hnx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases mem_image.mp hnx with ⟨b, hb, hba⟩
    have hba' : b = -a := neg_inj.mp hba
    exact hV.neg_notMem ha (hba' ▸ hb)
  · intro x hx0
    rcases hV.mem_or_neg_mem hx0 with hx | hnx
    · exact Or.inr (mem_image.mpr ⟨x, hx, rfl⟩)
    · exact Or.inl (mem_image.mpr ⟨-x, hnx, neg_neg x⟩)

/-- Any nonempty zero-sum subset `B` of a group half-set `V` has cardinality at least `3`. -/
theorem IsGroupHalfSet.three_le_of_zero_sum {V B : Finset G} (hV : IsGroupHalfSet V)
    (hBV : B ⊆ V) (hne : B.Nonempty) (hsum : ∑ x ∈ B, x = 0) : 3 ≤ #B := by
  classical
  by_contra hlt
  have h12 : #B = 1 ∨ #B = 2 := by
    have hpos : 0 < #B := card_pos.mpr hne
    omega
  rcases h12 with h1 | h2
  · obtain ⟨x, hBx⟩ := card_eq_one.mp h1
    rw [hBx, sum_singleton] at hsum
    exact hV.zero_notMem (hsum ▸ hBV (hBx ▸ mem_singleton_self x))
  · obtain ⟨x, y, hxy, hBxy⟩ := card_eq_two.mp h2
    rw [hBxy, sum_pair hxy] at hsum
    have hy : y = -x := eq_neg_of_add_eq_zero_right hsum
    exact hV.neg_notMem (hBV (hBxy ▸ mem_insert_self x {y}))
      (hy ▸ hBV (hBxy ▸ mem_insert_of_mem (mem_singleton_self y)))

/-- Transporting a group half-set along an additive isomorphism `e : G ≃+ H`. -/
lemma IsGroupHalfSet.map {H : Type*} [AddCommGroup H] (e : G ≃+ H) {V : Finset G}
    (hV : IsGroupHalfSet V) : IsGroupHalfSet (V.map e.toEquiv.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_map]
    rintro ⟨x, hx, hx0⟩
    exact hV.zero_notMem (e.map_eq_zero_iff.mp hx0 ▸ hx)
  · intro y hy hny
    rcases mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [mem_map] at hny
    rcases hny with ⟨z, hz, hzx⟩
    have hzx' : z = -x := e.injective (by simpa [map_neg] using hzx)
    exact hV.neg_notMem hx (hzx' ▸ hz)
  · intro y hy0
    have hsy : e.symm y ≠ 0 := mt e.symm.map_eq_zero_iff.mp hy0
    rcases hV.mem_or_neg_mem hsy with hx | hnx
    · exact Or.inl (mem_map.mpr ⟨e.symm y, hx, e.apply_symm_apply y⟩)
    · refine Or.inr (mem_map.mpr ⟨-e.symm y, hnx, ?_⟩)
      simp

/-- Additive isomorphisms preserve and reflect `BlockDesign.IsGroupHalfSet`. -/
@[grind =]
theorem isGroupHalfSet_map_iff {H : Type*} [AddCommGroup H] (e : G ≃+ H) {V : Finset G} :
    IsGroupHalfSet (V.map e.toEquiv.toEmbedding) ↔ IsGroupHalfSet V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  have hsymm := h.map e.symm
  have heq : (V.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = V := by
    ext x
    simp
  rwa [heq] at hsymm

end GroupHalfSets

/-! ### Section 2: Integer Half-Sets of `[-v, v]` and Embedding into `ZMod (2 * v + 1)` -/

section IntHalfSets

/-- A finite set `V : Finset ℤ` is a *half-set of `[-v, v]`* (`BlockDesign.IsIntHalfSet`) if
`V ⊆ [-v, v] \ {0}` and for every integer `1 ≤ x ≤ v`, `x ∈ V` or `-x ∈ V` (and never both). -/
def IsIntHalfSet (v : ℕ) (V : Finset ℤ) : Prop :=
  (∀ x ∈ V, -(v : ℤ) ≤ x ∧ x ≤ v) ∧ (0 : ℤ) ∉ V ∧ (∀ x ∈ V, -x ∉ V) ∧
    ∀ x : ℤ, 1 ≤ x → x ≤ v → x ∈ V ∨ -x ∈ V

/-- Definitional unfolding of `BlockDesign.IsIntHalfSet`. -/
lemma isIntHalfSet_def (v : ℕ) (V : Finset ℤ) :
    IsIntHalfSet v V ↔
      (∀ x ∈ V, -(v : ℤ) ≤ x ∧ x ≤ v) ∧ (0 : ℤ) ∉ V ∧ (∀ x ∈ V, -x ∉ V) ∧
        ∀ x : ℤ, 1 ≤ x → x ≤ v → x ∈ V ∨ -x ∈ V :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsIntHalfSet`. -/
@[simp, grind =]
lemma isIntHalfSet_iff {v : ℕ} {V : Finset ℤ} :
    IsIntHalfSet v V ↔
      (∀ x ∈ V, -(v : ℤ) ≤ x ∧ x ≤ v) ∧ (0 : ℤ) ∉ V ∧ (∀ x ∈ V, -x ∉ V) ∧
        ∀ x : ℤ, 1 ≤ x → x ≤ v → x ∈ V ∨ -x ∈ V :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsIntHalfSet` via `Finset.Icc (-(v : ℤ)) v`. -/
lemma isIntHalfSet_iff_Icc {v : ℕ} {V : Finset ℤ} :
    IsIntHalfSet v V ↔
      V ⊆ Icc (-(v : ℤ)) v ∧ (0 : ℤ) ∉ V ∧ Disjoint V (V.image (-·)) ∧
        ∀ x ∈ Icc (-(v : ℤ)) v, x ≠ 0 → x ∈ V ∨ -x ∈ V := by
  rw [isIntHalfSet_def]
  have hsub : (∀ x ∈ V, -(v : ℤ) ≤ x ∧ x ≤ v) ↔ V ⊆ Icc (-(v : ℤ)) v := by
    simp [subset_iff]
  have hdisj : (∀ x ∈ V, -x ∉ V) ↔ Disjoint V (V.image (-·)) := by
    rw [disjoint_left]
    refine ⟨fun h x hx hximg ↦ ?_, fun h x hx hnx ↦ ?_⟩
    · rcases mem_image.mp hximg with ⟨y, hy, rfl⟩
      exact h y hy (by simpa using hx)
    · exact h hnx (mem_image.mpr ⟨x, hx, rfl⟩)
  have hcov : (∀ x : ℤ, 1 ≤ x → x ≤ v → x ∈ V ∨ -x ∈ V) ↔
      ∀ x ∈ Icc (-(v : ℤ)) v, x ≠ 0 → x ∈ V ∨ -x ∈ V := by
    refine ⟨fun h x hx hx0 ↦ ?_, fun h x hx1 hxv ↦ ?_⟩
    · rw [Finset.mem_Icc] at hx
      rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · exact (h (-x) (by omega) (by omega)).symm.imp (fun hn ↦ by simpa using hn) id
      · exact h x (by omega) hx.2
    · exact h x (Finset.mem_Icc.mpr ⟨by omega, hxv⟩) (by omega)
  rw [hsub, hdisj, hcov]

/-- Every element of an integer half-set `V` of `[-v, v]` lies in `Icc (-(v : ℤ)) v`. -/
lemma IsIntHalfSet.mem_Icc {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) {x : ℤ} (hx : x ∈ V) :
    x ∈ Icc (-(v : ℤ)) v :=
  Finset.mem_Icc.mpr (hV.1 x hx)

/-- Zero never belongs to an integer half-set. -/
lemma IsIntHalfSet.zero_notMem {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) : (0 : ℤ) ∉ V :=
  hV.2.1

/-- If `x` lies in an integer half-set `V`, then `-x ∉ V`. -/
lemma IsIntHalfSet.neg_notMem {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) {x : ℤ}
    (hx : x ∈ V) : -x ∉ V :=
  hV.2.2.1 x hx

/-- For every `x ∈ V` in an integer half-set of `[-v, v]`, `x.natAbs ∈ Icc 1 v`. -/
lemma IsIntHalfSet.natAbs_mem_Icc {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) {x : ℤ}
    (hx : x ∈ V) : x.natAbs ∈ Icc 1 v := by
  have hx0 : x ≠ 0 := fun h ↦ hV.zero_notMem (h ▸ hx)
  have hbound := hV.1 x hx
  rw [Finset.mem_Icc]
  omega

/-- Taking `Int.natAbs` injects an integer half-set `V` onto `Finset.Icc 1 v`. -/
lemma IsIntHalfSet.image_natAbs_eq {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) :
    V.image Int.natAbs = Icc 1 v := by
  ext m
  rw [mem_image, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mp (hV.natAbs_mem_Icc hx)
  · rintro ⟨hm1, hmv⟩
    rcases hV.2.2.2 (m : ℤ) (by omega) (by omega) with hm | hnm
    · exact ⟨(m : ℤ), hm, Int.natAbs_natCast m⟩
    · exact ⟨-(m : ℤ), hnm, by simp⟩

/-- Every integer half-set of `[-v, v]` has cardinality `v`. -/
theorem IsIntHalfSet.card {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) : #V = v := by
  have hinj : Set.InjOn Int.natAbs V := by
    intro x hx y hy hxy
    rcases Int.natAbs_eq_natAbs_iff.mp hxy with rfl | hneg
    · rfl
    · have hnx : -x ∈ V := by rw [hneg, neg_neg]; exact hy
      exact absurd hnx (hV.neg_notMem hx)
  calc
    #V = #(V.image Int.natAbs) := (card_image_of_injOn hinj).symm
    _ = #(Icc 1 v) := by rw [hV.image_natAbs_eq]
    _ = v := by simp [Nat.card_Icc]

/-- The map `x ↦ x.natAbs` is injective on any integer half-set `V`. -/
lemma IsIntHalfSet.injOn_natAbs {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) :
    Set.InjOn Int.natAbs V := by
  intro x hx y hy hxy
  rcases Int.natAbs_eq_natAbs_iff.mp hxy with rfl | hneg
  · rfl
  · have hnx : -x ∈ V := by rw [hneg, neg_neg]; exact hy
    exact absurd hnx (hV.neg_notMem hx)

/-- Any nonempty zero-sum subset `B` of an integer half-set `V` has cardinality at least `3`. -/
theorem IsIntHalfSet.three_le_of_zero_sum {v : ℕ} {V B : Finset ℤ} (hV : IsIntHalfSet v V)
    (hBV : B ⊆ V) (hne : B.Nonempty) (hsum : ∑ x ∈ B, x = 0) : 3 ≤ #B := by
  by_contra hlt
  have h12 : #B = 1 ∨ #B = 2 := by
    have hpos : 0 < #B := card_pos.mpr hne
    omega
  rcases h12 with h1 | h2
  · obtain ⟨x, hBx⟩ := card_eq_one.mp h1
    rw [hBx, sum_singleton] at hsum
    exact hV.zero_notMem (hsum ▸ hBV (hBx ▸ mem_singleton_self x))
  · obtain ⟨x, y, hxy, hBxy⟩ := card_eq_two.mp h2
    rw [hBxy, sum_pair hxy] at hsum
    have hy : y = -x := eq_neg_of_add_eq_zero_right hsum
    exact hV.neg_notMem (hBV (hBxy ▸ mem_insert_self x {y}))
      (hy ▸ hBV (hBxy ▸ mem_insert_of_mem (mem_singleton_self y)))

private lemma sum_Icc_one_mul_two (v : ℕ) : 2 * ∑ m ∈ Icc 1 v, m = v * (v + 1) := by
  induction v with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    ring

/-- The element sum of an integer half-set `V` of `[-v, v]` is even if and only if
`v ≡ 0` or `3 (mod 4)`. -/
theorem IsIntHalfSet.even_sum_iff {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) :
    Even (∑ x ∈ V, x) ↔ 4 ∣ v ∨ v % 4 = 3 := by
  have hcongr : ∑ x ∈ V, (x % 2) = ∑ m ∈ Icc 1 v, ((m : ℤ) % 2) := by
    have heq : ∑ x ∈ V, ((x.natAbs : ℤ) % 2) = ∑ m ∈ Icc 1 v, ((m : ℤ) % 2) := by
      rw [← hV.image_natAbs_eq, sum_image]
      intro a ha b hb hab
      exact hV.injOn_natAbs ha hb hab
    rw [← heq]
    refine sum_congr rfl fun x _ ↦ ?_
    omega
  have hmod2 : (∑ x ∈ V, x) % 2 = (∑ m ∈ Icc 1 v, (m : ℤ)) % 2 := by
    calc
      (∑ x ∈ V, x) % 2 = (∑ x ∈ V, (x % 2)) % 2 := by rw [Finset.sum_int_mod]
      _ = (∑ m ∈ Icc 1 v, ((m : ℤ) % 2)) % 2 := by rw [hcongr]
      _ = (∑ m ∈ Icc 1 v, (m : ℤ)) % 2 := by rw [← Finset.sum_int_mod]
  have hsum_nat : 2 * ∑ m ∈ Icc 1 v, m = v * (v + 1) := sum_Icc_one_mul_two v
  have hdiv : 2 ∣ ∑ m ∈ Icc 1 v, m ↔ 4 ∣ v * (v + 1) := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, by omega⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, by omega⟩
  have hmod4 : 4 ∣ v * (v + 1) ↔ 4 ∣ v ∨ v % 4 = 3 := by
    let d : ℕ := v / 4
    have hcases : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have h4 : 4 ∣ v := Nat.dvd_of_mod_eq_zero h0
      exact iff_of_true (dvd_mul_of_dvd_left h4 _) (Or.inl h4)
    · have hk : v = 4 * d + 1 := by dsimp [d]; omega
      refine iff_of_false ?_ (by omega)
      rintro ⟨q, hq⟩
      rw [hk] at hq
      ring_nf at hq
      omega
    · have hk : v = 4 * d + 2 := by dsimp [d]; omega
      refine iff_of_false ?_ (by omega)
      rintro ⟨q, hq⟩
      rw [hk] at hq
      ring_nf at hq
      omega
    · have hk : v = 4 * d + 3 := by dsimp [d]; omega
      refine iff_of_true ⟨(d + 1) * (4 * d + 3), ?_⟩ (Or.inr h3)
      rw [hk]
      ring
  have hnat_even : Even (∑ m ∈ Icc 1 v, m) ↔ 4 ∣ v ∨ v % 4 = 3 := by
    rw [even_iff_two_dvd, hdiv, hmod4]
  have hint_even : Even (∑ x ∈ V, x) ↔ (∑ x ∈ V, x) % 2 = 0 := Int.even_iff
  have hnat_even' : Even (∑ m ∈ Icc 1 v, m) ↔ (∑ m ∈ Icc 1 v, (m : ℤ)) % 2 = 0 := by
    rw [even_iff_two_dvd, ← Int.natCast_dvd_natCast]
    simp only [Nat.cast_sum, Nat.cast_ofNat]
    omega
  rw [hint_even, hmod2, ← hnat_even', hnat_even]

private lemma eq_of_abs_le_of_dvd_two_mul_add_one {v : ℕ} {a b : ℤ}
    (ha : -(v : ℤ) ≤ a ∧ a ≤ v) (hb : -(v : ℤ) ≤ b ∧ b ≤ v)
    (hdvd : ((2 * v + 1 : ℕ) : ℤ) ∣ a - b) : a = b := by
  rcases hdvd with ⟨q, hq⟩
  push_cast at hq
  have hsub : -2 * (v : ℤ) ≤ a - b ∧ a - b ≤ 2 * (v : ℤ) := by omega
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (2 * (v : ℤ) + 1) * q ≤ -(2 * (v : ℤ) + 1) := by nlinarith
      linarith
    · have hle : 2 * (v : ℤ) + 1 ≤ (2 * (v : ℤ) + 1) * q := by nlinarith
      linarith
  rw [hq0, mul_zero] at hq
  omega

/-- The canonical quotient map `ℤ → ZMod (2 * v + 1)` is injective on any integer half-set `V`
of `[-v, v]`. -/
lemma IsIntHalfSet.injOn_zmodCast {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) :
    Set.InjOn (Int.cast : ℤ → ZMod (2 * v + 1)) V := by
  intro x hx y hy hxy
  rw [ZMod.intCast_eq_intCast_iff] at hxy
  exact eq_of_abs_le_of_dvd_two_mul_add_one (hV.1 x hx) (hV.1 y hy) (Int.ModEq.dvd hxy.symm)

/-- Viewing an integer half-set `V` of `[-v, v]` modulo `2 * v + 1` produces a group half-set
of `ZMod (2 * v + 1)`. -/
theorem IsIntHalfSet.isGroupHalfSet_zmod {v : ℕ} {V : Finset ℤ} (hV : IsIntHalfSet v V) :
    IsGroupHalfSet (V.image (Int.cast : ℤ → ZMod (2 * v + 1))) := by
  have : NeZero (2 * v + 1) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_image]
    rintro ⟨x, hx, hx0⟩
    have hdvd : ((2 * v + 1 : ℕ) : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x _).mp hx0
    have h0b : -(v : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ v :=
      ⟨Int.neg_nonpos_of_nonneg (Nat.cast_nonneg v), Nat.cast_nonneg v⟩
    have hxzero : x = 0 :=
      eq_of_abs_le_of_dvd_two_mul_add_one (hV.1 x hx) h0b (by simpa using hdvd)
    exact hV.zero_notMem (hxzero ▸ hx)
  · intro g hg hng
    rcases mem_image.mp hg with ⟨x, hx, rfl⟩
    rcases mem_image.mp hng with ⟨y, hy, hyx⟩
    have hx' : -(v : ℤ) ≤ -x ∧ -x ≤ v := by have := hV.1 x hx; omega
    have heq : (y : ZMod (2 * v + 1)) = ((-x : ℤ) : ZMod (2 * v + 1)) := by
      simpa [Int.cast_neg] using hyx
    rw [ZMod.intCast_eq_intCast_iff] at heq
    have hyeq : y = -x :=
      eq_of_abs_le_of_dvd_two_mul_add_one (hV.1 y hy) hx' (Int.ModEq.dvd heq.symm)
    exact hV.neg_notMem hx (hyeq ▸ hy)
  · intro g hg0
    let k : ℕ := g.val
    have hk_lt : k < 2 * v + 1 := ZMod.val_lt g
    have hk_pos : 0 < k := by
      by_contra hle
      have hk0 : k = 0 := by omega
      exact hg0 (by rw [← ZMod.natCast_zmod_val g, show g.val = 0 from hk0]; simp)
    have hcast : (k : ZMod (2 * v + 1)) = g := by simp [k]
    by_cases hkv : k ≤ v
    · rcases hV.2.2.2 (k : ℤ) (by omega) (by omega) with hkmem | hnkmem
      · exact Or.inl (mem_image.mpr ⟨(k : ℤ), hkmem, by rw [Int.cast_natCast, hcast]⟩)
      · exact Or.inr (mem_image.mpr ⟨-(k : ℤ), hnkmem,
          by rw [Int.cast_neg, Int.cast_natCast, hcast]⟩)
    · have hkv' : v + 1 ≤ k := by omega
      let m : ℕ := 2 * v + 1 - k
      have hm1 : 1 ≤ m := by omega
      have hmv : m ≤ v := by omega
      have hmcast : (m : ZMod (2 * v + 1)) = -g := by
        have hm_eq : (m : ℤ) = (2 * v + 1 : ℕ) - (k : ℤ) := by omega
        have hm_z : ((m : ℤ) : ZMod (2 * v + 1)) = -g := by
          rw [hm_eq, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub,
            Int.cast_natCast, hcast]
        simpa [Int.cast_natCast] using hm_z
      rcases hV.2.2.2 (m : ℤ) (by omega) (by omega) with hmmem | hnmmem
      · exact Or.inr (mem_image.mpr ⟨(m : ℤ), hmmem, by rw [Int.cast_natCast, hmcast]⟩)
      · exact Or.inl (mem_image.mpr ⟨-(m : ℤ), hnmmem,
          by rw [Int.cast_neg, Int.cast_natCast, hmcast, neg_neg]⟩)

/-- Canonical interval `Icc 1 v` as an integer half-set of `[-v, v]`. -/
lemma isIntHalfSet_Icc_one (v : ℕ) : IsIntHalfSet v (Icc (1 : ℤ) v) := by
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x hx1 hxv ↦ Or.inl (Finset.mem_Icc.mpr ⟨hx1, hxv⟩)⟩
  · rw [Finset.mem_Icc] at hx; omega
  · simp
  · intro x hx hnx
    rw [Finset.mem_Icc] at hx hnx
    omega

end IntHalfSets

/-! ### Section 3: Resolvable $(v, k; r)$ Spaces and Configuration Bridges -/

section ResolvableSpaces

/-- An indexed family `classes : Fin r → Finset (Finset α)` of `r` partitions of `V : Finset α`
into `k`-subsets is a *resolvable $(v, k; r)$ space* (`BlockDesign.IsResolvableSpace`) if
`0 < v`, `0 < k`, `0 < r`, `#V = v`, each `classes i` partitions `V` into `k`-element blocks, and
any two blocks from distinct parallel classes intersect in at most one point. -/
def IsResolvableSpace {α : Type*} (V : Finset α) (v k r : ℕ)
    (classes : Fin r → Finset (Finset α)) : Prop :=
  0 < v ∧ 0 < k ∧ 0 < r ∧ #V = v ∧
    (∀ i : Fin r,
      (∀ B ∈ classes i, #B = k) ∧
      (∀ B₁ ∈ classes i, ∀ B₂ ∈ classes i, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      (∀ B ∈ classes i, B ⊆ V) ∧
      (∀ x ∈ V, ∃ B ∈ classes i, x ∈ B)) ∧
    ∀ i j : Fin r, i ≠ j → ∀ A ∈ classes i, ∀ B ∈ classes j,
      (by classical exact #(A ∩ B)) ≤ 1

/-- Definitional unfolding of `BlockDesign.IsResolvableSpace` without `[DecidableEq α]`. -/
lemma isResolvableSpace_def {α : Type*} (V : Finset α) (v k r : ℕ)
    (classes : Fin r → Finset (Finset α)) :
    IsResolvableSpace V v k r classes ↔
      0 < v ∧ 0 < k ∧ 0 < r ∧ #V = v ∧
        (∀ i : Fin r,
          (∀ B ∈ classes i, #B = k) ∧
          (∀ B₁ ∈ classes i, ∀ B₂ ∈ classes i, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
          (∀ B ∈ classes i, B ⊆ V) ∧
          (∀ x ∈ V, ∃ B ∈ classes i, x ∈ B)) ∧
        ∀ i j : Fin r, i ≠ j → ∀ A ∈ classes i, ∀ B ∈ classes j,
          (by classical exact #(A ∩ B)) ≤ 1 :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsResolvableSpace` under `[DecidableEq α]`. -/
@[simp, grind =]
lemma isResolvableSpace_iff {α : Type*} [DecidableEq α] {V : Finset α} {v k r : ℕ}
    {classes : Fin r → Finset (Finset α)} :
    IsResolvableSpace V v k r classes ↔
      0 < v ∧ 0 < k ∧ 0 < r ∧ #V = v ∧
        (∀ i : Fin r,
          (∀ B ∈ classes i, #B = k) ∧
          (∀ B₁ ∈ classes i, ∀ B₂ ∈ classes i, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
          (∀ B ∈ classes i, B ⊆ V) ∧
          (∀ x ∈ V, ∃ B ∈ classes i, x ∈ B)) ∧
        ∀ i j : Fin r, i ≠ j → ∀ A ∈ classes i, ∀ B ∈ classes j, #(A ∩ B) ≤ 1 := by
  rw [isResolvableSpace_def]
  congr!

section Projections

variable {α : Type*} {V : Finset α} {v k r : ℕ} {classes : Fin r → Finset (Finset α)}

/-- Point count `v` of a resolvable space is positive. -/
lemma IsResolvableSpace.v_pos (h : IsResolvableSpace V v k r classes) : 0 < v := h.1

/-- Block size `k` of a resolvable space is positive. -/
lemma IsResolvableSpace.k_pos (h : IsResolvableSpace V v k r classes) : 0 < k := h.2.1

/-- Resolution degree `r` of a resolvable space is positive. -/
lemma IsResolvableSpace.r_pos (h : IsResolvableSpace V v k r classes) : 0 < r := h.2.2.1

/-- Ground set `V` of a resolvable `(v, k; r)` space has cardinality `v`. -/
lemma IsResolvableSpace.card_ground (h : IsResolvableSpace V v k r classes) : #V = v :=
  h.2.2.2.1

/-- Every block in any parallel class `classes i` has cardinality `k`. -/
lemma IsResolvableSpace.card_block (h : IsResolvableSpace V v k r classes) (i : Fin r)
    {B : Finset α} (hB : B ∈ classes i) : #B = k :=
  (h.2.2.2.2.1 i).1 B hB

/-- Distinct blocks in the same parallel class `classes i` are disjoint. -/
lemma IsResolvableSpace.pairwiseDisjoint (h : IsResolvableSpace V v k r classes) (i : Fin r)
    {B₁ B₂ : Finset α} (h₁ : B₁ ∈ classes i) (h₂ : B₂ ∈ classes i) (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ :=
  (h.2.2.2.2.1 i).2.1 B₁ h₁ B₂ h₂ hne

/-- Every block in any parallel class `classes i` is a subset of `V`. -/
lemma IsResolvableSpace.subset_ground (h : IsResolvableSpace V v k r classes) (i : Fin r)
    {B : Finset α} (hB : B ∈ classes i) : B ⊆ V :=
  (h.2.2.2.2.1 i).2.2.1 B hB

/-- Every point `x ∈ V` belongs to some block of `classes i`. -/
lemma IsResolvableSpace.exists_mem (h : IsResolvableSpace V v k r classes) (i : Fin r)
    {x : α} (hx : x ∈ V) : ∃ B ∈ classes i, x ∈ B :=
  (h.2.2.2.2.1 i).2.2.2 x hx

/-- Any two blocks from distinct parallel classes intersect in at most one point. -/
lemma IsResolvableSpace.card_inter_le_one [DecidableEq α]
    (h : IsResolvableSpace V v k r classes) {i j : Fin r} (hij : i ≠ j)
    {A B : Finset α} (hA : A ∈ classes i) (hB : B ∈ classes j) : #(A ∩ B) ≤ 1 :=
  (isResolvableSpace_iff.mp h).2.2.2.2.2 i j hij A hA B hB

/-- Every block in a resolvable space is nonempty. -/
lemma IsResolvableSpace.nonempty_of_mem (h : IsResolvableSpace V v k r classes) (i : Fin r)
    {B : Finset α} (hB : B ∈ classes i) : B.Nonempty :=
  card_pos.mp ((h.card_block i hB).symm ▸ h.k_pos)

/-- Every point `x ∈ V` lies in a unique block of `classes i`. -/
lemma IsResolvableSpace.existsUnique_mem (h : IsResolvableSpace V v k r classes) (i : Fin r)
    {x : α} (hx : x ∈ V) : ∃! B, B ∈ classes i ∧ x ∈ B := by
  obtain ⟨B, hB, hxB⟩ := h.exists_mem i hx
  refine ⟨B, ⟨hB, hxB⟩, fun B' ⟨hB', hxB'⟩ ↦ ?_⟩
  by_contra hne
  exact disjoint_left.mp (h.pairwiseDisjoint i hB' hB hne) hxB' hxB

/-- Each parallel class `classes i` induces a canonical `Finpartition V`. -/
@[expose] def IsResolvableSpace.toFinpartition [DecidableEq α]
    (h : IsResolvableSpace V v k r classes) (i : Fin r) : Finpartition V where
  parts := classes i
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    exact fun B₁ h₁ B₂ h₂ hne ↦ h.pairwiseDisjoint i h₁ h₂ hne
  sup_parts := by
    apply le_antisymm
    · exact Finset.sup_le fun B hB ↦ h.subset_ground i hB
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := h.exists_mem i hx
      exact mem_sup.mpr ⟨B, hB, hxB⟩
  bot_notMem := fun hbot ↦ (h.nonempty_of_mem i hbot).ne_empty rfl

/-- The parts of `(h.toFinpartition i)` coincide with `classes i`. -/
@[simp, grind =]
lemma IsResolvableSpace.toFinpartition_parts [DecidableEq α]
    (h : IsResolvableSpace V v k r classes) (i : Fin r) :
    (h.toFinpartition i).parts = classes i := rfl

/-- Counting ground elements across blocks of `classes i` yields `#(classes i) * k = v`. -/
theorem IsResolvableSpace.card_class_mul (h : IsResolvableSpace V v k r classes) (i : Fin r) :
    #(classes i) * k = v := by
  classical
  have hsum : ∑ B ∈ classes i, #B = #V := (h.toFinpartition i).sum_card_parts
  have hconst : ∑ B ∈ classes i, #B = #(classes i) * k := by
    rw [sum_const_nat fun B hB ↦ h.card_block i hB]
  have hv : #V = v := h.card_ground
  omega

/-- The block size `k` divides `v`, and each class has `v / k` blocks. -/
lemma IsResolvableSpace.k_dvd_v (h : IsResolvableSpace V v k r classes) : k ∣ v :=
  ⟨#(classes ⟨0, h.r_pos⟩), by
    rw [mul_comm, h.card_class_mul ⟨0, h.r_pos⟩]⟩

/-- Every parallel class has cardinality `v / k`. -/
lemma IsResolvableSpace.card_class_eq (h : IsResolvableSpace V v k r classes) (i : Fin r) :
    #(classes i) = v / k := by
  have hm := h.card_class_mul i
  have hk := h.k_pos
  exact Nat.eq_div_of_mul_eq_left hk.ne' hm

/-- Restricting blocks in `classes i` to the point subtype `↥V`. -/
noncomputable def subtypeClass (V : Finset α) (P : Finset (Finset α)) : Finset (Finset ↥V) := by
  classical exact P.image (Finset.subtype (· ∈ V))

/-- Membership characterization for `BlockDesign.subtypeClass`. -/
lemma mem_subtypeClass [DecidableEq α] {P : Finset (Finset α)} {B' : Finset ↥V} :
    B' ∈ subtypeClass V P ↔ ∃ B ∈ P, B.subtype (· ∈ V) = B' := by
  classical
  rw [subtypeClass]
  simp only [mem_image]
  congr!

/-- Each parallel class `classes i` restricts on `↥V` to a `BlockDesign.IsParallelClass`. -/
theorem IsResolvableSpace.isParallelClass_subtype
    (h : IsResolvableSpace V v k r classes) (i : Fin r) :
    IsParallelClass (subtypeClass V (classes i)) := by
  classical
  refine isParallelClass_iff_forall.mpr ⟨?_, ?_, ?_⟩
  · intro B' hB'
    rcases mem_subtypeClass.mp hB' with ⟨B, hB, rfl⟩
    obtain ⟨x, hx⟩ := h.nonempty_of_mem i hB
    exact ⟨⟨x, h.subset_ground i hB hx⟩, mem_subtype.mpr hx⟩
  · intro B₁' h₁' B₂' h₂' hne
    rcases mem_subtypeClass.mp h₁' with ⟨B₁, h₁, rfl⟩
    rcases mem_subtypeClass.mp h₂' with ⟨B₂, h₂, rfl⟩
    have hneB : B₁ ≠ B₂ := fun hEq ↦ hne (congrArg (Finset.subtype _) hEq)
    rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_subtype] at hx₁ hx₂
    exact disjoint_left.mp (h.pairwiseDisjoint i h₁ h₂ hneB) hx₁ hx₂
  · intro x
    obtain ⟨B, hB, hxB⟩ := h.exists_mem i x.property
    exact ⟨B.subtype (· ∈ V), mem_subtypeClass.mpr ⟨B, hB, rfl⟩, mem_subtype.mpr hxB⟩

/-- When `2 ≤ k`, distinct parallel classes `classes i` and `classes j` share no blocks. -/
theorem IsResolvableSpace.disjoint_classes_of_two_le (h : IsResolvableSpace V v k r classes)
    (hk : 2 ≤ k) {i j : Fin r} (hij : i ≠ j) : Disjoint (classes i) (classes j) := by
  classical
  rw [disjoint_left]
  intro B hBi hBj
  have hinter := h.card_inter_le_one hij hBi hBj
  rw [inter_self, h.card_block i hBi] at hinter
  omega

/-- When `2 ≤ k`, the subtype parallel classes are pairwise disjoint and form a
`BlockDesign.IsResolution` of their union on `↥V`. -/
theorem IsResolvableSpace.isResolution_of_two_le [DecidableEq α]
    (h : IsResolvableSpace V v k r classes) (hk : 2 ≤ k) :
    IsResolution
      ((univ : Finset (Fin r)).biUnion (fun i ↦ subtypeClass V (classes i)))
      ((univ : Finset (Fin r)).image (fun i ↦ subtypeClass V (classes i))) := by
  refine isResolution_iff.mpr ⟨⟨subtypeClass V (classes ⟨0, h.r_pos⟩),
    mem_image_of_mem _ (mem_univ _)⟩, ?_, ?_, ?_⟩
  · intro P hP
    rcases mem_image.mp hP with ⟨i, -, rfl⟩
    exact h.isParallelClass_subtype i
  · rw [coe_image, Set.PairwiseDisjoint]
    intro P₁ hP₁ P₂ hP₂ hne
    rcases (Set.mem_image _ _ _).mp hP₁ with ⟨i, -, rfl⟩
    rcases (Set.mem_image _ _ _).mp hP₂ with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun heq ↦ hne (congrArg (fun t ↦ subtypeClass V (classes t)) heq)
    rw [Function.onFun, id_eq, disjoint_left]
    intro B' h₁ h₂
    rcases mem_subtypeClass.mp h₁ with ⟨B₁, hB₁, rfl⟩
    rcases mem_subtypeClass.mp h₂ with ⟨B₂, hB₂, hB₂eq⟩
    have hsub1 : B₁ ⊆ V := h.subset_ground i hB₁
    have hsub2 : B₂ ⊆ V := h.subset_ground j hB₂
    have hBeq : B₁ = B₂ := by
      ext x
      constructor
      · intro hx
        have hmem : (⟨x, hsub1 hx⟩ : ↥V) ∈ B₁.subtype (· ∈ V) := mem_subtype.mpr hx
        rw [← hB₂eq, mem_subtype] at hmem
        exact hmem
      · intro hx
        have hmem : (⟨x, hsub2 hx⟩ : ↥V) ∈ B₂.subtype (· ∈ V) := mem_subtype.mpr hx
        rw [hB₂eq, mem_subtype] at hmem
        exact hmem
    exact disjoint_left.mp (h.disjoint_classes_of_two_le hk hij) hB₁ (hBeq ▸ hB₂)
  · ext B'
    simp only [mem_biUnion, mem_univ, true_and, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hB'⟩
      exact ⟨i, hB'⟩
    · rintro ⟨i, hB'⟩
      exact ⟨subtypeClass V (classes i), ⟨i, rfl⟩, hB'⟩

/-- Every resolvable space induces a `Configuration.PartialLinear` incidence structure on `↥V`
whose lines are all blocks of its parallel classes. -/
theorem IsResolvableSpace.partialLinear [DecidableEq α]
    (h : IsResolvableSpace V v k r classes) :
    Configuration.PartialLinear ↥V
      ((univ : Finset (Fin r)).biUnion (fun i ↦ subtypeClass V (classes i))) := by
  rw [Configuration.partialLinear_iff]
  intro p₁ p₂ l₁ l₂ hp₁₁ hp₂₁ hp₁₂ hp₂₂
  rcases mem_biUnion.mp l₁.property with ⟨i, -, hl₁i⟩
  rcases mem_biUnion.mp l₂.property with ⟨j, -, hl₂j⟩
  rcases mem_subtypeClass.mp hl₁i with ⟨B₁, hB₁, hB₁eq⟩
  rcases mem_subtypeClass.mp hl₂j with ⟨B₂, hB₂, hB₂eq⟩
  have hp1B1 : p₁.val ∈ B₁ := mem_subtype.mp (hB₁eq ▸ hp₁₁)
  have hp2B1 : p₂.val ∈ B₁ := mem_subtype.mp (hB₁eq ▸ hp₂₁)
  have hp1B2 : p₁.val ∈ B₂ := mem_subtype.mp (hB₂eq ▸ hp₁₂)
  have hp2B2 : p₂.val ∈ B₂ := mem_subtype.mp (hB₂eq ▸ hp₂₂)
  rcases eq_or_ne i j with rfl | hij
  · by_cases hBeq : B₁ = B₂
    · exact Or.inr (Subtype.ext (hB₁eq.symm.trans (hBeq ▸ hB₂eq)))
    · exact absurd hp1B2 (disjoint_left.mp (h.pairwiseDisjoint i hB₁ hB₂ hBeq) hp1B1)
  · by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · have hpval : p₁.val ≠ p₂.val := fun heq ↦ hp (Subtype.ext heq)
      have hsub : ({p₁.val, p₂.val} : Finset α) ⊆ B₁ ∩ B₂ := by
        intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hp1B1, hp1B2⟩
        · exact mem_inter.mpr ⟨hp2B1, hp2B2⟩
      have hc := card_le_card hsub
      rw [card_pair hpval] at hc
      have hle := h.card_inter_le_one hij hB₁ hB₂
      omega

/-- When `2 ≤ k`, the incidence configuration `(↥V, blocks)` of a `(v, k; r)` resolvable space
is `(r, k)`-tactical (`Configuration.IsTactical`), and `#blocks * k = v * r`. -/
theorem IsResolvableSpace.isTactical_of_two_le [DecidableEq α]
    (h : IsResolvableSpace V v k r classes) (hk : 2 ≤ k) :
    Configuration.IsTactical ↥V
      ((univ : Finset (Fin r)).biUnion (fun i ↦ subtypeClass V (classes i))) r k := by
  let blocks : Finset (Finset ↥V) :=
    (univ : Finset (Fin r)).biUnion (fun i ↦ subtypeClass V (classes i))
  have hdisj_sub : ∀ i j : Fin r, i ≠ j →
      Disjoint (subtypeClass V (classes i)) (subtypeClass V (classes j)) := by
    intro i j hij
    rw [disjoint_left]
    intro B' h₁ h₂
    rcases mem_subtypeClass.mp h₁ with ⟨B₁, hB₁, rfl⟩
    rcases mem_subtypeClass.mp h₂ with ⟨B₂, hB₂, hB₂eq⟩
    have hBeq : B₁ = B₂ := by
      ext z
      constructor
      · intro hz
        have hz' : (⟨z, h.subset_ground i hB₁ hz⟩ : ↥V) ∈ B₁.subtype (· ∈ V) := mem_subtype.mpr hz
        rw [← hB₂eq, mem_subtype] at hz'
        exact hz'
      · intro hz
        have hz' : (⟨z, h.subset_ground j hB₂ hz⟩ : ↥V) ∈ B₂.subtype (· ∈ V) := mem_subtype.mpr hz
        rw [hB₂eq, mem_subtype] at hz'
        exact hz'
    exact disjoint_left.mp (h.disjoint_classes_of_two_le hk hij) hB₁ (hBeq ▸ hB₂)
  rw [Configuration.isTactical_iff]
  refine ⟨⟨fun _ ↦ inferInstance, fun p ↦ ?_⟩, fun _ ↦ inferInstance, fun l ↦ ?_⟩
  · have heq : {l : blocks // p ∈ l} ≃ (blocks.filter fun B' ↦ p ∈ B') :=
      { toFun := fun l ↦ ⟨l.val.val, mem_filter.mpr ⟨l.val.property, l.property⟩⟩
        invFun := fun b ↦ ⟨⟨b.val, (mem_filter.mp b.property).1⟩, (mem_filter.mp b.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfilt : blocks.filter (p ∈ ·) =
        (univ : Finset (Fin r)).biUnion fun i ↦ (subtypeClass V (classes i)).filter (p ∈ ·) := by
      ext B'
      simp only [blocks, mem_filter, mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, hp⟩ ↦ ⟨i, hi, hp⟩, fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, hp⟩⟩
    have hdisj_filt : (Set.univ : Set (Fin r)).PairwiseDisjoint
        (fun i ↦ (subtypeClass V (classes i)).filter (p ∈ ·)) := fun i _ j _ hij ↦
      (hdisj_sub i j hij).mono (filter_subset _ _) (filter_subset _ _)
    rw [Configuration.lineCount, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
      hfilt, card_biUnion (fun i _ j _ hij ↦ hdisj_filt trivial trivial hij)]
    have h1 : ∀ i : Fin r, #((subtypeClass V (classes i)).filter (p ∈ ·)) = 1 :=
      fun i ↦ (h.isParallelClass_subtype i).card_filter_mem_eq_one p
    simp only [h1, sum_const, card_fin, smul_eq_mul, mul_one]
  · rw [Configuration.pointCount, Nat.card_eq_fintype_card]
    rcases mem_biUnion.mp l.property with ⟨i, -, hl⟩
    rcases mem_subtypeClass.mp hl with ⟨B, hB, hBeq⟩
    have hcard_l : #l.val = k := by
      rw [← hBeq, card_subtype]
      have hfilter : B.filter (· ∈ V) = B :=
        filter_true_of_mem fun x hx ↦ h.subset_ground i hB hx
      rw [hfilter, h.card_block i hB]
    have heq : {p : ↥V // p ∈ l} ≃ l.val :=
      { toFun := fun p ↦ ⟨p.val, p.property⟩
        invFun := fun p ↦ ⟨p.val, p.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, hcard_l]

/-- Whenever `2 ≤ r`, any block of a second parallel class injects into the first parallel class,
forcing `k * k ≤ v`. -/
theorem IsResolvableSpace.mul_self_le_of_two_le (h : IsResolvableSpace V v k r classes)
    (hr : 2 ≤ r) : k * k ≤ v := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨x, hx⟩ := card_pos.mp (h.card_ground.symm ▸ h.v_pos)
  obtain ⟨B₀, hB₀, -⟩ := h.exists_mem i₁ hx
  have hsub : ∀ a ∈ B₀, ∃ B ∈ classes i₀, a ∈ B := fun a ha ↦
    h.exists_mem i₀ (h.subset_ground i₁ hB₀ ha)
  let f : B₀ → classes i₀ :=
      fun a ↦ ⟨(hsub a.val a.property).choose, (hsub a.val a.property).choose_spec.1⟩
  have hinj : Function.Injective f := by
    intro a₁ a₂ heq
    have ha₁ : a₁.val ∈ (f a₁).val := (hsub a₁.val a₁.property).choose_spec.2
    have ha₂ : a₂.val ∈ (f a₂).val := (hsub a₂.val a₂.property).choose_spec.2
    rw [← heq] at ha₂
    by_contra hane
    have hne_val : a₁.val ≠ a₂.val := fun hval ↦ hane (Subtype.ext hval)
    have hpair : ({a₁.val, a₂.val} : Finset α) ⊆ (f a₁).val ∩ B₀ := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨ha₁, a₁.property⟩
      · exact mem_inter.mpr ⟨ha₂, a₂.property⟩
    have hc := card_le_card hpair
    rw [card_pair hne_val] at hc
    have hle := h.card_inter_le_one hne (f a₁).property hB₀
    omega
  have hcard_le : k ≤ #(classes i₀) := by
    have hcard_f : Fintype.card B₀ ≤ Fintype.card (classes i₀) :=
      Fintype.card_le_of_injective f hinj
    simpa [Fintype.card_coe, h.card_block i₁ hB₀] using hcard_f
  calc
    k * k ≤ #(classes i₀) * k := Nat.mul_le_mul_right k hcard_le
    _ = v := h.card_class_mul i₀

/-- For any nonempty `V : Finset α` (`#V = v > 0`) and `r > 0`, repeating the singleton partition
`r` times yields a `(v, 1; r)` resolvable space. -/
theorem isResolvableSpace_one {α : Type*} [DecidableEq α] (V : Finset α) (hv : 0 < #V)
    {r : ℕ} (hr : 0 < r) :
    IsResolvableSpace V (#V) 1 r (fun _ ↦ V.image (fun x ↦ ({x} : Finset α))) := by
  rw [isResolvableSpace_iff]
  refine ⟨hv, Nat.one_pos, hr, rfl, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩, fun _ _ _ A hA B hB ↦ ?_⟩
  · intro B hB
    rcases mem_image.mp hB with ⟨x, -, rfl⟩
    exact card_singleton x
  · intro B₁ h₁ B₂ h₂ hne
    rcases mem_image.mp h₁ with ⟨x₁, -, rfl⟩
    rcases mem_image.mp h₂ with ⟨x₂, -, rfl⟩
    rw [disjoint_singleton]
    exact fun hx ↦ hne (congrArg _ hx)
  · intro B hB
    rcases mem_image.mp hB with ⟨x, hx, rfl⟩
    exact singleton_subset_iff.mpr hx
  · intro x hx
    exact ⟨{x}, mem_image.mpr ⟨x, hx, rfl⟩, mem_singleton_self x⟩
  · rcases mem_image.mp hA with ⟨x, -, rfl⟩
    calc
      #({x} ∩ B) ≤ #({x} : Finset α) := card_le_card inter_subset_left
      _ = 1 := card_singleton x

/-- A `(v, 1; r)` space is unique: every parallel class consists of the singleton subsets of `V`.
-/
theorem IsResolvableSpace.eq_singleton_of_k_eq_one [DecidableEq α]
    (h : IsResolvableSpace V v 1 r classes) (i : Fin r) :
    classes i = V.image (fun x ↦ ({x} : Finset α)) := by
  ext B
  rw [mem_image]
  refine ⟨fun hB ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := card_eq_one.mp (h.card_block i hB)
    exact ⟨x, h.subset_ground i hB (mem_singleton_self x), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨B, hB, hxB⟩ := h.exists_mem i hx
    obtain ⟨y, rfl⟩ := card_eq_one.mp (h.card_block i hB)
    rw [mem_singleton] at hxB
    exact hxB ▸ hB

/-- Transporting a resolvable space along a map `f : α → β` that is injective on `V`. -/
lemma IsResolvableSpace.image_of_injOn {β : Type*} [DecidableEq β]
    (h : IsResolvableSpace V v k r classes) {f : α → β} (hf : Set.InjOn f V) :
    IsResolvableSpace (V.image f) v k r (fun i ↦ (classes i).image (Finset.image f)) := by
  classical
  rw [isResolvableSpace_iff]
  refine ⟨h.v_pos, h.k_pos, h.r_pos, (card_image_of_injOn hf).trans h.card_ground,
    fun i ↦ ⟨?_, ?_, ?_, ?_⟩, fun i j hij A' hA' B' hB' ↦ ?_⟩
  · intro B' hB'
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    have hfB : Set.InjOn f B := hf.mono (h.subset_ground i hB)
    exact (card_image_of_injOn hfB).trans (h.card_block i hB)
  · intro B₁' h₁ B₂' h₂ hne
    rcases mem_image.mp h₁ with ⟨B₁, hB₁, rfl⟩
    rcases mem_image.mp h₂ with ⟨B₂, hB₂, rfl⟩
    have hneB : B₁ ≠ B₂ := fun hEq ↦ hne (congrArg (Finset.image f) hEq)
    rw [disjoint_left]
    intro y hy₁ hy₂
    rcases mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_image.mp hy₂ with ⟨x₂, hx₂, hx21⟩
    have hxEq : x₁ = x₂ :=
      hf (h.subset_ground i hB₁ hx₁) (h.subset_ground i hB₂ hx₂) hx21.symm
    exact disjoint_left.mp (h.pairwiseDisjoint i hB₁ hB₂ hneB) hx₁ (hxEq ▸ hx₂)
  · intro B' hB'
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact image_subset_image (h.subset_ground i hB)
  · intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨B, hB, hxB⟩ := h.exists_mem i hx
    exact ⟨B.image f, mem_image.mpr ⟨B, hB, rfl⟩, mem_image.mpr ⟨x, hxB, rfl⟩⟩
  · rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    have hinter_eq : A.image f ∩ B.image f = (A ∩ B).image f := by
      ext y
      simp only [mem_inter, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx21⟩⟩
        have hxEq : x₁ = x₂ :=
          hf (h.subset_ground i hA hx₁) (h.subset_ground j hB hx₂) hx21.symm
        exact ⟨x₁, ⟨hx₁, hxEq ▸ hx₂⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
        exact ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
    rw [hinter_eq]
    exact (card_image_le).trans (h.card_inter_le_one hij hA hB)

end Projections

end ResolvableSpaces

/-! ### Section 4: $(v, k; r)$ Heffter Spaces over Abelian Groups -/

section HeffterSpaces

variable {G : Type*} [AddCommGroup G]

/-- A `(v, k; r)`-*Heffter space* (`BlockDesign.IsHeffterSpace`) over an additive commutative group
`G` is a resolvable `(v, k; r)` space on a half-set `V ⊆ G` whose blocks all sum to zero in `G`.
-/
def IsHeffterSpace (V : Finset G) (v k r : ℕ) (classes : Fin r → Finset (Finset G)) : Prop :=
  IsGroupHalfSet V ∧ IsResolvableSpace V v k r classes ∧
    ∀ i : Fin r, Finset.IsZeroSumBlocks (classes i)

/-- Definitional unfolding of `BlockDesign.IsHeffterSpace`. -/
lemma isHeffterSpace_def (V : Finset G) (v k r : ℕ) (classes : Fin r → Finset (Finset G)) :
    IsHeffterSpace V v k r classes ↔
      IsGroupHalfSet V ∧ IsResolvableSpace V v k r classes ∧
        ∀ i : Fin r, Finset.IsZeroSumBlocks (classes i) :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsHeffterSpace`. -/
@[simp, grind =]
lemma isHeffterSpace_iff {V : Finset G} {v k r : ℕ} {classes : Fin r → Finset (Finset G)} :
    IsHeffterSpace V v k r classes ↔
      IsGroupHalfSet V ∧ IsResolvableSpace V v k r classes ∧
        ∀ i : Fin r, Finset.IsZeroSumBlocks (classes i) :=
  Iff.rfl

/-- The point set of a Heffter space is a half-set of `G`. -/
lemma IsHeffterSpace.isGroupHalfSet {V : Finset G} {v k r : ℕ}
    {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) :
    IsGroupHalfSet V := h.1

/-- Underlying resolvable `(v, k; r)` space of a Heffter space. -/
lemma IsHeffterSpace.isResolvableSpace {V : Finset G} {v k r : ℕ}
    {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) :
    IsResolvableSpace V v k r classes := h.2.1

/-- Every parallel class of a Heffter space consists of zero-sum blocks in `G`. -/
lemma IsHeffterSpace.isZeroSumBlocks {V : Finset G} {v k r : ℕ}
    {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) (i : Fin r) :
    Finset.IsZeroSumBlocks (classes i) := h.2.2 i

/-- Every `(v, k; r)` Heffter space over `G` is `G`-additive in the sense of
`Finset.IsAdditiveDesign` on the point subtype `↥V`. -/
theorem IsHeffterSpace.isAdditiveDesign [DecidableEq G] {V : Finset G} {v k r : ℕ}
    {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) :
    ((univ : Finset (Fin r)).biUnion (fun i ↦ subtypeClass V (classes i))).IsAdditiveDesign := by
  refine Finset.IsAdditiveDesign.of_injective (Subtype.val : ↥V → G) Subtype.coe_injective
    fun B' hB' ↦ ?_
  rcases mem_biUnion.mp hB' with ⟨i, -, hB'i⟩
  rcases mem_subtypeClass.mp hB'i with ⟨B, hB, rfl⟩
  have heq : ∑ x ∈ B.subtype (· ∈ V), (x : G) = ∑ y ∈ B, y := by
    refine sum_bij (fun x _ ↦ (x : G)) (fun x hx ↦ mem_subtype.mp hx)
      (fun _ _ _ _ hxy ↦ Subtype.ext hxy) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨⟨y, h.isResolvableSpace.subset_ground i hB hy⟩, mem_subtype.mpr hy, rfl⟩
  rw [heq]
  exact h.isZeroSumBlocks i B hB

/-- Every `(v, k; r)` Heffter space has block size at least `3`. -/
theorem IsHeffterSpace.three_le_blockSize {V : Finset G} {v k r : ℕ}
    {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) : 3 ≤ k := by
  have hs := h.isResolvableSpace
  obtain ⟨x, hx⟩ := card_pos.mp (hs.card_ground.symm ▸ hs.v_pos)
  let i₀ : Fin r := ⟨0, hs.r_pos⟩
  obtain ⟨B, hB, -⟩ := hs.exists_mem i₀ hx
  rw [← hs.card_block i₀ hB]
  exact h.isGroupHalfSet.three_le_of_zero_sum (hs.subset_ground i₀ hB)
    (hs.nonempty_of_mem i₀ hB) (h.isZeroSumBlocks i₀ B hB)

/-- A finite abelian group carrying a `(v, k; r)` Heffter space has order `2 * v + 1`. -/
theorem IsHeffterSpace.card_ground_group [Fintype G] {V : Finset G} {v k r : ℕ}
    {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) :
    Fintype.card G = 2 * v + 1 := by
  rw [h.isGroupHalfSet.card_ground, h.isResolvableSpace.card_ground]

/-- Transporting a Heffter space along an additive isomorphism `e : G ≃+ H`. -/
lemma IsHeffterSpace.map {H : Type*} [AddCommGroup H] (e : G ≃+ H) {V : Finset G}
    {v k r : ℕ} {classes : Fin r → Finset (Finset G)} (h : IsHeffterSpace V v k r classes) :
    IsHeffterSpace (V.map e.toEquiv.toEmbedding) v k r
      (fun i ↦ (classes i).map e.finsetCongr.toEmbedding) := by
  classical
  refine ⟨h.isGroupHalfSet.map e, ?_, fun i B' hB' ↦ ?_⟩
  · have himgV : V.map e.toEquiv.toEmbedding = V.image e := by
      ext y
      simp only [mem_map, mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩, fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩⟩
    have himgC : (fun i ↦ (classes i).map e.finsetCongr.toEmbedding) =
        fun i ↦ (classes i).image (Finset.image e) := by
      ext i B'
      simp only [mem_map, mem_image, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      constructor
      · rintro ⟨B, hB, rfl⟩
        refine ⟨B, hB, ?_⟩
        ext y
        simp only [mem_map, mem_image, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩, fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩⟩
      · rintro ⟨B, hB, rfl⟩
        refine ⟨B, hB, ?_⟩
        ext y
        simp only [mem_map, mem_image, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩, fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩⟩
    rw [himgV, himgC]
    exact h.isResolvableSpace.image_of_injOn fun _ _ _ _ heq ↦ e.injective heq
  · rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, sum_map]
    change ∑ x ∈ B, e x = 0
    rw [← map_sum, h.isZeroSumBlocks i B hB, map_zero]

/-- Explicit `(3, 3; 1)` Heffter space witness `{1, 2, 4}` over `ZMod 7`. -/
theorem isHeffterSpace_zmodSevenWitness :
    IsHeffterSpace ({1, 2, 4} : Finset (ZMod 7)) 3 3 1 (fun _ ↦ {{1, 2, 4}}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isGroupHalfSet_iff]
    refine ⟨by decide, fun x hx ↦ ?_, fun x hx0 ↦ ?_⟩
    · revert x; decide
    · revert x; decide
  · rw [isResolvableSpace_iff]
    refine ⟨by decide, by decide, by decide, by decide, fun i ↦ ⟨?_, ?_, ?_, ?_⟩,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩
    · intro B hB; rw [mem_singleton.mp hB]; decide
    · intro B₁ h₁ B₂ h₂ hne
      exact absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne
    · intro B hB; rw [mem_singleton.mp hB]
    · intro x hx; exact ⟨{1, 2, 4}, mem_singleton_self _, hx⟩
  · intro _
    rw [Finset.isZeroSumBlocks_iff]
    intro B hB
    rw [mem_singleton.mp hB]
    decide

end HeffterSpaces

end BlockDesign
