module

public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.SimplicialOrder

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simplicial Compression and Harper's Vertex-Isoperimetric Theorem

This module develops coordinatewise simplicial compression on `SimpleGraph.hypercubeGraph n` and
proves Harper's vertex-isoperimetric theorem: among all subsets of a given cardinality, initial
segments of the simplicial order minimize closed neighborhoods and exterior vertex boundaries.

## Main definitions

* `PaperLib.SimpleGraph.sliceFinset`, `PaperLib.SimpleGraph.compressFinset`,
  `PaperLib.SimpleGraph.simplicialWeightSum`: coordinate slices, simplicial compression along
  coordinate `i`, and potential function.

## Main results

* `PaperLib.SimpleGraph.sliceFinset_setClosedNeighborFinset`,
  `PaperLib.SimpleGraph.card_compressFinset`,
  `PaperLib.SimpleGraph.simplicialWeightSum_compressFinset_le`: slice neighborhood identity,
  cardinality preservation, and strict potential decrease under non-trivial compression.
* `PaperLib.SimpleGraph.card_setClosedNeighborFinset_simplicialSegment_le`,
  `PaperLib.SimpleGraph.card_setVertexBoundaryFinset_simplicialSegment_le`: Harper's
  vertex-isoperimetric theorem in closed-neighborhood and exterior-boundary forms.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory 1(3)
  (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
* L. H. Harper, *Global Methods for Combinatorial Isoperimetric Problems*, Cambridge University
  Press, 2004. DOI: `10.1017/cbo9780511616679`.
* Simone Costa, Stefano Della Fiore, *A bandwidth refinement of the Erdős distinct subset sums
  bound*, arXiv:2609.27941 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

section Compression

/-- The `b`-slice of `A : Finset (Fin (n + 1) → Bool)` along coordinate `i : Fin (n + 1)`,
projected to `Fin n → Bool` via `Fin.insertNth i b`. -/
def sliceFinset {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (A : Finset (Fin (n + 1) → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ Fin.insertNth i b x ∈ A

/-- Definitional unfolding of `PaperLib.SimpleGraph.sliceFinset`. -/
theorem sliceFinset_def {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (A : Finset (Fin (n + 1) → Bool)) :
    sliceFinset i b A = Finset.univ.filter fun x ↦ Fin.insertNth i b x ∈ A := by
  rfl

@[simp, grind =]
theorem mem_sliceFinset {n : ℕ} {i : Fin (n + 1)} {b : Bool}
    {A : Finset (Fin (n + 1) → Bool)} {x : Fin n → Bool} :
    x ∈ sliceFinset i b A ↔ Fin.insertNth i b x ∈ A := by
  simp [sliceFinset_def]

private theorem insertNth_removeNth_of_eq {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    {y : Fin (n + 1) → Bool} (hy : y i = b) :
    Fin.insertNth i b (i.removeNth y) = y :=
  Fin.insertNth_eq_iff.mpr ⟨hy.symm, rfl⟩

private theorem sliceFinset_union_eq {n : ℕ} (i : Fin (n + 1))
    (B : Finset (Fin (n + 1) → Bool)) :
    B = (sliceFinset i false B).image (Fin.insertNth i false) ∪
      (sliceFinset i true B).image (Fin.insertNth i true) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_image, mem_sliceFinset]
  constructor
  · intro hyB
    cases hyi : y i
    · left
      refine ⟨i.removeNth y, ?_, insertNth_removeNth_of_eq i false hyi⟩
      rwa [insertNth_removeNth_of_eq i false hyi]
    · right
      refine ⟨i.removeNth y, ?_, insertNth_removeNth_of_eq i true hyi⟩
      rwa [insertNth_removeNth_of_eq i true hyi]
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx

private theorem sliceFinset_disjoint {n : ℕ} (i : Fin (n + 1))
    (S₀ S₁ : Finset (Fin n → Bool)) :
    Disjoint (S₀.image (Fin.insertNth (α := fun _ ↦ Bool) i false))
      (S₁.image (Fin.insertNth (α := fun _ ↦ Bool) i true)) := by
  rw [Finset.disjoint_left]
  rintro y hy0 hy1
  rw [Finset.mem_image] at hy0 hy1
  rcases hy0 with ⟨x₀, _, rfl⟩
  rcases hy1 with ⟨x₁, _, heq⟩
  have h0 := congrFun heq i
  simp at h0

private theorem insertNth_bool_inj {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) i b) :=
  Fin.insertNth_right_injective (α := fun _ ↦ Bool) b

/-- Total cardinality splits across the `false` and `true` coordinate slices. -/
theorem card_sliceFinset_false_add_true {n : ℕ} (i : Fin (n + 1))
    (A : Finset (Fin (n + 1) → Bool)) :
    (sliceFinset i false A).card + (sliceFinset i true A).card = A.card := by
  conv_rhs => rw [sliceFinset_union_eq i A]
  rw [Finset.card_union_of_disjoint (sliceFinset_disjoint i _ _),
    Finset.card_image_of_injective (sliceFinset i false A) (insertNth_bool_inj i false),
    Finset.card_image_of_injective (sliceFinset i true A) (insertNth_bool_inj i true)]

/-- Monotonicity of `PaperLib.SimpleGraph.sliceFinset` under subset inclusion. -/
theorem sliceFinset_mono {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    {A B : Finset (Fin (n + 1) → Bool)} (hAB : A ⊆ B) :
    sliceFinset i b A ⊆ sliceFinset i b B := fun _ hx ↦
  mem_sliceFinset.mpr (hAB (mem_sliceFinset.mp hx))

/-- Slice characterization of the closed neighborhood of `A` in `hypercubeGraph (n + 1)`:
`(N[A])_b = N_{Q_n}[A_b] ∪ A_{!b}`. -/
theorem sliceFinset_setClosedNeighborFinset {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (A : Finset (Fin (n + 1) → Bool)) :
    sliceFinset i b (setClosedNeighborFinset (hypercubeGraph (n + 1)) A) =
      setClosedNeighborFinset (hypercubeGraph n) (sliceFinset i b A) ∪ sliceFinset i (!b) A := by
  ext x
  rw [Finset.mem_union, mem_sliceFinset, mem_setClosedNeighborFinset (hypercubeGraph (n + 1)),
    mem_setClosedNeighborFinset (hypercubeGraph n), mem_sliceFinset, mem_sliceFinset]
  constructor
  · rintro (hxA | ⟨y, hyA, hyx⟩)
    · exact Or.inl (Or.inl hxA)
    · rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not] at hyx
      obtain ⟨p, hy_eq⟩ := hyx
      rcases eq_or_ne p i with rfl | hpi
      · right
        have hy_ins : y = Fin.insertNth p (!b) x := by
          rw [hy_eq]
          ext j
          rcases eq_or_ne j p with rfl | hjp
          · simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjp
            simp
        rwa [← hy_ins]
      · left
        right
        obtain ⟨p₀, rfl⟩ := Fin.exists_succAbove_eq hpi
        refine ⟨Function.update x p₀ !(x p₀), ?_, ?_⟩
        · rw [mem_sliceFinset]
          have hy_ins : y = Fin.insertNth i b (Function.update x p₀ !(x p₀)) := by
            rw [hy_eq]
            ext j
            rcases eq_or_ne j i with rfl | hji
            · simp
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
              rcases eq_or_ne k p₀ with rfl | hkp
              · simp
              · have hne : i.succAbove k ≠ i.succAbove p₀ :=
                  (Fin.succAbove_right_injective (p := i)).ne hkp
                simp [Function.update_of_ne hkp, Function.update_of_ne hne]
          rw [← hy_ins]
          exact hyA
        · rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
          exact ⟨p₀, rfl⟩
  · rintro ((hxA | ⟨u, huA, hux⟩) | hxb)
    · exact Or.inl hxA
    · right
      obtain ⟨p₀, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hux
      refine ⟨Fin.insertNth i b u, mem_sliceFinset.mp huA, ?_⟩
      rw [hypercubeGraph_adj_iff_exists_update_not]
      refine ⟨i.succAbove p₀, ?_⟩
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        rcases eq_or_ne k p₀ with rfl | hkp
        · simp
        · have hne : i.succAbove k ≠ i.succAbove p₀ :=
            (Fin.succAbove_right_injective (p := i)).ne hkp
          simp [Function.update_of_ne hkp, Function.update_of_ne hne]
    · right
      refine ⟨Fin.insertNth i (!b) x, hxb, ?_⟩
      rw [hypercubeGraph_adj_iff_exists_update_not]
      refine ⟨i, ?_⟩
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp

/-- Coordinatewise simplicial compression of `A : Finset (Fin (n + 1) → Bool)` along
coordinate `i : Fin (n + 1)`: replaces each slice `sliceFinset i b A` with the initial segment
of the same cardinality. -/
def compressFinset {n : ℕ} (i : Fin (n + 1))
    (A : Finset (Fin (n + 1) → Bool)) : Finset (Fin (n + 1) → Bool) :=
  (simplicialSegment n (sliceFinset i false A).card).image (Fin.insertNth i false) ∪
    (simplicialSegment n (sliceFinset i true A).card).image (Fin.insertNth i true)

/-- Definitional unfolding of `PaperLib.SimpleGraph.compressFinset`. -/
theorem compressFinset_def {n : ℕ} (i : Fin (n + 1)) (A : Finset (Fin (n + 1) → Bool)) :
    compressFinset i A =
      (simplicialSegment n (sliceFinset i false A).card).image (Fin.insertNth i false) ∪
        (simplicialSegment n (sliceFinset i true A).card).image (Fin.insertNth i true) := by
  rfl

@[simp, grind =]
theorem sliceFinset_compressFinset {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (A : Finset (Fin (n + 1) → Bool)) :
    sliceFinset i b (compressFinset i A) = simplicialSegment n (sliceFinset i b A).card := by
  ext x
  rw [mem_sliceFinset, compressFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  cases b
  · constructor
    · rintro (⟨y, hy, heq⟩ | ⟨y, _, heq⟩)
      · rcases (Fin.insertNth_inj).mp heq with ⟨_, rfl⟩
        exact hy
      · have h0 := congrFun heq i
        simp at h0
    · intro hx
      exact Or.inl ⟨x, hx, rfl⟩
  · constructor
    · rintro (⟨y, _, heq⟩ | ⟨y, hy, heq⟩)
      · have h0 := congrFun heq i
        simp at h0
      · rcases (Fin.insertNth_inj).mp heq with ⟨_, rfl⟩
        exact hy
    · intro hx
      exact Or.inr ⟨x, hx, rfl⟩

/-- `PaperLib.SimpleGraph.compressFinset` preserves cardinality. -/
theorem card_compressFinset {n : ℕ} (i : Fin (n + 1)) (A : Finset (Fin (n + 1) → Bool)) :
    (compressFinset i A).card = A.card := by
  rw [← card_sliceFinset_false_add_true i (compressFinset i A),
    sliceFinset_compressFinset, sliceFinset_compressFinset,
    card_simplicialSegment, card_simplicialSegment, card_sliceFinset_false_add_true]
  · calc
      (sliceFinset i true A).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
        Finset.card_le_univ _
      _ = 2 ^ n := by simp
  · calc
      (sliceFinset i false A).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
        Finset.card_le_univ _
      _ = 2 ^ n := by simp

/-- Potential function summing simplicial indices over `A : Finset (Fin n → Bool)`. -/
def simplicialWeightSum {n : ℕ} (A : Finset (Fin n → Bool)) : ℕ :=
  ∑ x ∈ A, simplicialIndex x

/-- Definitional unfolding of `PaperLib.SimpleGraph.simplicialWeightSum`. -/
theorem simplicialWeightSum_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    simplicialWeightSum A = ∑ x ∈ A, simplicialIndex x := by
  rfl

private theorem sum_image_simplicialSegment_le {n : ℕ} (f : (Fin n → Bool) → ℕ)
    (hf : ∀ ⦃x y : Fin n → Bool⦄, simplicialLt x y → f x < f y)
    (S : Finset (Fin n → Bool)) :
    ∑ x ∈ simplicialSegment n S.card, f x ≤ ∑ x ∈ S, f x ∧
      (∑ x ∈ simplicialSegment n S.card, f x = ∑ x ∈ S, f x →
        S = simplicialSegment n S.card) := by
  let I : Finset (Fin n → Bool) := simplicialSegment n S.card
  have hS_le : S.card ≤ 2 ^ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  have hI_card : I.card = S.card := card_simplicialSegment hS_le
  have hdiff_card : (I \ S).card = (S \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I S
    have h2 := Finset.card_sdiff_add_card_inter S I
    rw [Finset.inter_comm] at h2
    omega
  have hsplit_I : ∑ x ∈ I, f x = (∑ x ∈ I \ S, f x) + ∑ x ∈ I ∩ S, f x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
  have hsplit_S : ∑ x ∈ S, f x = (∑ x ∈ S \ I, f x) + ∑ x ∈ I ∩ S, f x := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S I),
      Finset.sdiff_union_inter]
  by_cases hne : (I \ S).Nonempty
  · have hne' : (S \ I).Nonempty := Finset.card_pos.mp (hdiff_card ▸ Finset.card_pos.mpr hne)
    obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image (I \ S) f hne
    obtain ⟨y₀, hy₀, hy₀_min⟩ := Finset.exists_min_image (S \ I) f hne'
    have hlt_xy : f x₀ < f y₀ := by
      refine hf ?_
      rw [← simplicialIndex_lt_iff]
      have hx₀I : simplicialIndex x₀ < S.card :=
        mem_simplicialSegment.mp (Finset.mem_sdiff.mp hx₀).1
      have hy₀I : S.card ≤ simplicialIndex y₀ :=
        Nat.le_of_not_lt (fun h ↦ (Finset.mem_sdiff.mp hy₀).2 (mem_simplicialSegment.mpr h))
      omega
    have hsum_I_le : ∑ x ∈ I \ S, f x ≤ (I \ S).card * f x₀ := by
      simpa using Finset.sum_le_card_nsmul (I \ S) f (f x₀) fun x hx ↦ hx₀_max x hx
    have hsum_S_ge : (S \ I).card * f y₀ ≤ ∑ y ∈ S \ I, f y := by
      simpa using Finset.card_nsmul_le_sum (S \ I) f (f y₀) fun y hy ↦ hy₀_min y hy
    have hcard_pos : 0 < (I \ S).card := Finset.card_pos.mpr hne
    have hmul : (I \ S).card * f x₀ < (S \ I).card * f y₀ := by
      rw [← hdiff_card]
      exact Nat.mul_lt_mul_of_pos_left hlt_xy hcard_pos
    have hstrict : ∑ x ∈ I \ S, f x < ∑ y ∈ S \ I, f y :=
      lt_of_le_of_lt hsum_I_le (lt_of_lt_of_le hmul hsum_S_ge)
    have hle_sum : ∑ x ∈ I, f x ≤ ∑ x ∈ S, f x := by omega
    have hne_sum : ∑ x ∈ I, f x ≠ ∑ x ∈ S, f x := by omega
    dsimp only [I] at hle_sum hne_sum
    exact ⟨hle_sum, fun heq ↦ absurd heq hne_sum⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard0 : (S \ I).card = 0 := hdiff_card ▸ hne ▸ rfl
    have hSI : S \ I = ∅ := Finset.card_eq_zero.mp hcard0
    have hEq : S = I := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hSI)
      (Finset.sdiff_eq_empty_iff_subset.mp hne)
    dsimp only [I] at hEq
    rw [← hEq]
    exact ⟨le_rfl, fun _ ↦ rfl⟩

/-- Simplicial compression does not increase `simplicialWeightSum`, and strictly decreases it
unless `A` is already compressed along coordinate `i`. -/
theorem simplicialWeightSum_compressFinset_le {n : ℕ} (i : Fin (n + 1))
    (A : Finset (Fin (n + 1) → Bool)) :
    simplicialWeightSum (compressFinset i A) ≤ simplicialWeightSum A ∧
      (simplicialWeightSum (compressFinset i A) = simplicialWeightSum A →
        compressFinset i A = A) := by
  have hsum_split : ∀ B : Finset (Fin (n + 1) → Bool),
      simplicialWeightSum B =
        (∑ x ∈ sliceFinset i false B, simplicialIndex (Fin.insertNth i false x)) +
          ∑ x ∈ sliceFinset i true B, simplicialIndex (Fin.insertNth i true x) := fun B ↦ by
    rw [simplicialWeightSum_def]
    conv_lhs => rw [sliceFinset_union_eq i B]
    rw [Finset.sum_union (sliceFinset_disjoint i _ _),
      Finset.sum_image (f := simplicialIndex) (insertNth_bool_inj i false).injOn,
      Finset.sum_image (f := simplicialIndex) (insertNth_bool_inj i true).injOn]
  have hmono : ∀ (b : Bool) ⦃x y : Fin n → Bool⦄,
      simplicialLt x y →
        simplicialIndex (Fin.insertNth i b x) < simplicialIndex (Fin.insertNth i b y) := by
    intro b x y hxy
    rw [simplicialIndex_lt_iff, simplicialLt_insertNth_iff]
    exact hxy
  have h0 := sum_image_simplicialSegment_le (fun x ↦ simplicialIndex (Fin.insertNth i false x))
    (hmono false) (sliceFinset i false A)
  have h1 := sum_image_simplicialSegment_le (fun x ↦ simplicialIndex (Fin.insertNth i true x))
    (hmono true) (sliceFinset i true A)
  rw [hsum_split (compressFinset i A), hsum_split A, sliceFinset_compressFinset,
    sliceFinset_compressFinset]
  refine ⟨Nat.add_le_add h0.1 h1.1, fun heq ↦ ?_⟩
  have h0_eq : sliceFinset i false A = simplicialSegment n (sliceFinset i false A).card :=
    h0.2 (by omega)
  have h1_eq : sliceFinset i true A = simplicialSegment n (sliceFinset i true A).card :=
    h1.2 (by omega)
  rw [compressFinset_def, ← h0_eq, ← h1_eq]
  exact (sliceFinset_union_eq i A).symm

end Compression

section HarperIsoperimetric

private theorem consecutive_complementary_n2 {n : ℕ}
    {A : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (hvA : v ∈ A) (hmin : ∀ w : Fin n → Bool, simplicialLt w u → w ∈ A)
    (hu_pos_wt : u ∈ setClosedNeighborFinset (hypercubeGraph n) A)
    (hwt_uv : cubeWeight u + cubeWeight v = n)
    (hwt_eq : cubeWeight u = cubeWeight v) (hru1 : cubeWeight u = 1) :
    ∀ y : Fin n → Bool, y ∈ setClosedNeighborFinset (hypercubeGraph n) A := by
  intro y
  by_cases hyA : y ∈ A
  · exact subset_setClosedNeighborFinset (hypercubeGraph n) A hyA
  have hwt_y : cubeWeight y = 0 ∨ cubeWeight y = 1 ∨ cubeWeight y = 2 := by
    have := cubeWeight_le y
    omega
  rcases hwt_y with hy0 | hy1 | hy2
  · exact absurd (hmin y (Or.inl (by omega))) hyA
  · by_cases hyu : y = u
    · rwa [hyu]
    · obtain ⟨q, hyq⟩ := cubeWeight_pos_iff.mp (by omega : 0 < cubeWeight y)
      let x : Fin n → Bool := Function.update y q false
      have hxy_wt : cubeWeight x + 1 = cubeWeight y := cubeWeight_update_false hyq
      have hxA : x ∈ A := hmin x (Or.inl (by omega))
      have hxy : (hypercubeGraph n).Adj x y := by
        rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
        exact ⟨q, by simp [x, hyq]⟩
      exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨x, hxA, hxy⟩)
  · have hq_ex : ∃ q : Fin n, v q = false := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ.filter fun j : Fin n ↦ v j = true) = Finset.univ := by
        ext j
        cases hvj : v j <;> simp_all
      have hcard : cubeWeight v = n := by rw [cubeWeight_def, huniv, Finset.card_fin]
      omega
    obtain ⟨q, hvq⟩ := hq_ex
    have hy_all : ∀ j : Fin n, y j = true := by
      have huniv : (Finset.univ.filter fun j : Fin n ↦ y j = true) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [← cubeWeight_def, Fintype.card_fin]
        omega
      intro j
      simpa using Finset.ext_iff.mp huniv j
    let y' : Fin n → Bool := Function.update v q true
    have hy'_wt : cubeWeight y' = cubeWeight v + 1 := cubeWeight_update_true hvq
    have hy'_all : ∀ j : Fin n, y' j = true := by
      have huniv : (Finset.univ.filter fun j : Fin n ↦ y' j = true) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [← cubeWeight_def, Fintype.card_fin]
        omega
      intro j
      simpa using Finset.ext_iff.mp huniv j
    have hy_eq : y = Function.update v q !(v q) := funext fun j ↦ by
      have h1 := hy_all j
      have h2 := hy'_all j
      dsimp only [y'] at h2
      simp [hvq, h1, h2]
    have hvy_adj : (hypercubeGraph n).Adj v y :=
      hypercubeGraph_adj_iff_exists_update_not.mpr ⟨q, hy_eq⟩
    exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨v, hvA, hvy_adj⟩)

private theorem consecutive_complementary_even {n : ℕ}
    {A : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (huv_lt : simplicialLt u v) (hcomp : ∀ i : Fin n, v i = !(u i))
    (hmin : ∀ w : Fin n → Bool, simplicialLt w u → w ∈ A)
    (hconsec : ∀ z : Fin n → Bool, ¬(simplicialLt u z ∧ simplicialLt z v))
    (hI_mem_A : ∀ x ∈ (A.erase v) ∪ {u}, x ≠ u → x ∈ A)
    (hu_nb : u ∈ setClosedNeighborFinset (hypercubeGraph n) A)
    (hn_pos : 0 < n) (hr2 : 2 ≤ cubeWeight u) (hwt_eq : cubeWeight u = cubeWeight v) :
    setClosedNeighborFinset (hypercubeGraph n) ((A.erase v) ∪ {u}) ⊆
      setClosedNeighborFinset (hypercubeGraph n) A := by
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hu0 : u i0 = true := by
    rw [simplicialLt_def] at huv_lt
    rcases huv_lt with hlt | ⟨_, j, hpre, huj, _⟩
    · omega
    · rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
      · rwa [← (Fin.ext hj0 : j = i0)]
      · have heq0 := hpre i0 hj_pos
        simp [hcomp i0] at heq0
  have hv0 : v i0 = false := by simp [hcomp i0, hu0]
  have hu_tail : ∃ k_last : Fin n, i0 < k_last ∧ u k_last = true := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun j : Fin n ↦ u j = true) ⊆ {i0} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_singleton]
      by_contra hji
      have hpos : i0 < j := Nat.pos_of_ne_zero fun h ↦ hji (Fin.ext h)
      exact absurd hj.2 (by simp [hall j hpos])
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton, ← cubeWeight_def] at hcard
    omega
  obtain ⟨k_last, hk_pos, hu_last⟩ := hu_tail
  intro y hyI
  rcases (mem_setClosedNeighborFinset (hypercubeGraph n)).mp hyI with hyI_mem | ⟨x, hxI, hxy⟩
  · by_cases hyu : y = u
    · rwa [hyu]
    · exact subset_setClosedNeighborFinset (hypercubeGraph n) A (hI_mem_A y hyI_mem hyu)
  · by_cases hxu : x = u
    · rw [hxu] at hxy
      rcases cubeWeight_adj hxy with hy_wt | hy_wt
      · obtain ⟨q, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxy
        have huq : u q = false := by
          cases huqf : u q
          · rfl
          · have h1 := cubeWeight_update_false huqf
            simp only [huqf, Bool.not_true] at hy_wt
            omega
        have hqk : q ≠ k_last := by
          intro h; rw [h, hu_last] at huq; exact Bool.false_ne_true huq.symm
        have hqi0 : q ≠ i0 := by
          intro h; rw [h, hu0] at huq; exact Bool.false_ne_true huq.symm
        let y' : Fin n → Bool := Function.update u q true
        let x' : Fin n → Bool := Function.update y' k_last false
        have hx'_wt : cubeWeight x' = cubeWeight u := by
          have h1 : cubeWeight y' = cubeWeight u + 1 := cubeWeight_update_true huq
          have h2 : y' k_last = true := by simp [y', Function.update_of_ne hqk.symm, hu_last]
          have h3 := cubeWeight_update_false h2
          dsimp only [x'] at h3 ⊢
          omega
        have hx'_lt : simplicialLt x' u := by
          have hx'0 : x' i0 = true := by
            have hki0 : i0 ≠ k_last := Fin.ne_of_lt hk_pos
            simp [x', y', Function.update_of_ne hki0, Function.update_of_ne hqi0.symm, hu0]
          have hne : x' ≠ u := by
            intro heq
            have hq := congrFun heq q
            simp [x', y', Function.update_of_ne hqk, huq] at hq
          rcases simplicialLt_trichotomous x' u with h | h | h
          · exact h
          · exact absurd h hne
          · exfalso
            have hx'_gt_v : simplicialLt v x' := by
              rcases simplicialLt_trichotomous v x' with hvx | rfl | hvx
              · exact hvx
              · simp [hv0] at hx'0
              · exact absurd ⟨h, hvx⟩ (hconsec x')
            rw [simplicialLt_def] at hx'_gt_v
            rcases hx'_gt_v with hlt | ⟨_, j, hpre, hvj, _⟩
            · omega
            · rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
              · rw [(Fin.ext hj0 : j = i0), hv0] at hvj
                exact Bool.false_ne_true hvj
              · have hpre0 := hpre i0 hj_pos
                rw [hv0, hx'0] at hpre0
                exact Bool.false_ne_true hpre0
        have hx'A : x' ∈ A := hmin x' hx'_lt
        have hx'y_adj : (hypercubeGraph n).Adj x' (Function.update u q !(u q)) := by
          rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
          refine ⟨k_last, ?_⟩
          have h2 : y' k_last = true := by simp [y', Function.update_of_ne hqk.symm, hu_last]
          simp [x', y', huq, h2]
        exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr
          (Or.inr ⟨x', hx'A, hx'y_adj⟩)
      · exact subset_setClosedNeighborFinset (hypercubeGraph n) A (hmin y (Or.inl (by omega)))
    · exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr
        (Or.inr ⟨x, hI_mem_A x hxI hxu, hxy⟩)

private theorem consecutive_complementary_odd_pos {n : ℕ}
    {A : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (hvA : v ∈ A) (huv_lt : simplicialLt u v)
    (hmin : ∀ w : Fin n → Bool, simplicialLt w u → w ∈ A)
    (hmax : ∀ w : Fin n → Bool, simplicialLt v w → w ∉ A)
    (hconsec : ∀ z : Fin n → Bool, ¬(simplicialLt u z ∧ simplicialLt z v))
    (hI_mem_A : ∀ x ∈ (A.erase v) ∪ {u}, x ≠ u → x ∈ A)
    (hu_nb : u ∈ setClosedNeighborFinset (hypercubeGraph n) A)
    (hv_wt : cubeWeight v = cubeWeight u + 1) (hu_pos : 0 < cubeWeight u) :
    setClosedNeighborFinset (hypercubeGraph n) ((A.erase v) ∪ {u}) ⊆
      setClosedNeighborFinset (hypercubeGraph n) A := by
  intro y hyI
  have hy_wt : cubeWeight y ≤ cubeWeight u + 1 := by
    rcases (mem_setClosedNeighborFinset (hypercubeGraph n)).mp hyI with hyI_mem | ⟨x, hxI, hxy⟩
    · by_cases hyu : y = u
      · rw [hyu]
        omega
      · have hy_le_v : simplicialLe y v := by
          by_contra hnot
          exact absurd (hI_mem_A y hyI_mem hyu)
            (hmax y (simplicialLt_iff_not_simplicialLe.mpr hnot))
        have := cubeWeight_le_of_simplicialLe hy_le_v
        omega
    · have hx_le_v : simplicialLe x v := by
        by_cases hxu : x = u
        · rw [hxu]
          exact Or.inr huv_lt
        · by_contra hnot
          exact absurd (hI_mem_A x hxI hxu)
            (hmax x (simplicialLt_iff_not_simplicialLe.mpr hnot))
      have hxv : x ≠ v := by
        intro heq
        rw [heq] at hxI
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hxI
        rcases hxI with ⟨hne, _⟩ | heq'
        · exact hne rfl
        · exact simplicialLt_irrefl _ (heq' ▸ huv_lt)
      have hlt : simplicialLt x v := hx_le_v.resolve_left hxv
      have hx_le_u : simplicialLe x u := by
        by_contra hnot
        exact hconsec x ⟨simplicialLt_iff_not_simplicialLe.mpr hnot, hlt⟩
      have := cubeWeight_le_of_simplicialLe hx_le_u
      rcases cubeWeight_adj hxy with h | h <;> omega
  rcases lt_or_eq_of_le hy_wt with hy_lt | hy_eq
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy_lt) with hy_lt_u | hy_eq_u
    · exact subset_setClosedNeighborFinset (hypercubeGraph n) A (hmin y (Or.inl hy_lt_u))
    · by_cases hyA : y ∈ A
      · exact subset_setClosedNeighborFinset (hypercubeGraph n) A hyA
      · have hy_eq_u' : y = u := by
          by_contra hyu
          have hu_lt_y : simplicialLt u y := by
            rcases simplicialLt_trichotomous u y with h | h | h
            · exact h
            · exact absurd h.symm hyu
            · exact absurd (hmin y h) hyA
          exact hconsec y ⟨hu_lt_y, Or.inl (by omega)⟩
        rwa [hy_eq_u']
  · by_cases hyv : y = v
    · rw [hyv]
      exact subset_setClosedNeighborFinset (hypercubeGraph n) A hvA
    · have hcard2 : 1 < #(Finset.univ.filter fun j : Fin n ↦ y j = true) := by
        rw [← cubeWeight_def]
        omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne_q⟩ := Finset.one_lt_card.mp hcard2
      rw [Finset.mem_filter] at hq₁ hq₂
      let x₁ : Fin n → Bool := Function.update y q₁ false
      let x₂ : Fin n → Bool := Function.update y q₂ false
      have hx₁_ne_x₂ : x₁ ≠ x₂ := by
        intro heq
        have hq := congrFun heq q₁
        simp [x₁, x₂, Function.update_of_ne hne_q, hq₁.2] at hq
      have hle1 : cubeWeight x₁ = cubeWeight u := by
        have h1 := cubeWeight_update_false hq₁.2
        dsimp only [x₁]
        omega
      have hle2 : cubeWeight x₂ = cubeWeight u := by
        have h2 := cubeWeight_update_false hq₂.2
        dsimp only [x₂]
        omega
      have hx_in_A : x₁ ∈ A ∨ x₂ ∈ A := by
        by_cases h1u : x₁ = u
        · right
          have h2u : x₂ ≠ u := fun h ↦ hx₁_ne_x₂ (h1u.trans h.symm)
          by_contra h2A
          rcases simplicialLt_trichotomous u x₂ with h | h | h
          · exact hconsec x₂ ⟨h, Or.inl (by omega)⟩
          · exact h2u h.symm
          · exact absurd (hmin x₂ h) h2A
        · left
          by_contra h1A
          rcases simplicialLt_trichotomous u x₁ with h | h | h
          · exact hconsec x₁ ⟨h, Or.inl (by omega)⟩
          · exact h1u h.symm
          · exact absurd (hmin x₁ h) h1A
      rcases hx_in_A with h1A | h2A
      · have hxy1 : (hypercubeGraph n).Adj x₁ y := by
          rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
          exact ⟨q₁, by simp [x₁, hq₁.2]⟩
        exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨x₁, h1A, hxy1⟩)
      · have hxy2 : (hypercubeGraph n).Adj x₂ y := by
          rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
          exact ⟨q₂, by simp [x₂, hq₂.2]⟩
        exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨x₂, h2A, hxy2⟩)

private theorem consecutive_complementary_le {n : ℕ}
    {A : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (huA : u ∉ A) (hvA : v ∈ A) (huv_lt : simplicialLt u v)
    (hcomp : ∀ i : Fin n, v i = !(u i))
    (hmin : ∀ w : Fin n → Bool, simplicialLt w u → w ∈ A)
    (hmax : ∀ w : Fin n → Bool, simplicialLt v w → w ∉ A)
    (hconsec : ∀ z : Fin n → Bool, ¬(simplicialLt u z ∧ simplicialLt z v)) :
    #(setClosedNeighborFinset (hypercubeGraph n) ((A.erase v) ∪ {u})) ≤
      #(setClosedNeighborFinset (hypercubeGraph n) A) := by
  let I : Finset (Fin n → Bool) := (A.erase v) ∪ {u}
  suffices hsub : setClosedNeighborFinset (hypercubeGraph n) I ⊆
      setClosedNeighborFinset (hypercubeGraph n) A by
    exact Finset.card_le_card hsub
  have hwt_uv : cubeWeight u + cubeWeight v = n := by
    have hsum : (Finset.univ.filter fun i : Fin n ↦ v i = true) =
        (Finset.univ.filter fun i : Fin n ↦ u i = false) := by
      ext i
      simp [hcomp i]
    rw [cubeWeight_def, cubeWeight_def, hsum]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ u i = true)
        (Finset.univ.filter fun i : Fin n ↦ u i = false) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp [h1] at h2
    have hunion : (Finset.univ.filter fun i : Fin n ↦ u i = true) ∪
        (Finset.univ.filter fun i : Fin n ↦ u i = false) = Finset.univ := by
      ext i
      cases u i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hwt_u_le_v : cubeWeight u ≤ cubeWeight v := cubeWeight_le_of_simplicialLe (Or.inr huv_lt)
  have hwt_gap : cubeWeight v ≤ cubeWeight u + 1 := by
    by_contra hbig
    push Not at hbig
    let w : ℕ := cubeWeight u + 1
    have hwn : w ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa [Fintype.card_fin] using (by omega : w ≤ n)
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hwn
    let z : Fin n → Bool := (hypercubeGraphIsoSubsetHypercubeGraph n).symm S
    have hzw : cubeWeight z = w := by
      rw [cubeWeight_def]
      have hset : (Finset.univ.filter fun i : Fin n ↦ z i = true) = S := by
        ext i
        simp [z, hypercubeGraphIsoSubsetHypercubeGraph_symm_apply]
      rw [hset, hScard]
    exact hconsec z ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have hI_mem_A : ∀ x ∈ I, x ≠ u → x ∈ A := by
    intro x hx hxu
    simp only [I, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx
    rcases hx with ⟨_, hxA⟩ | rfl
    · exact hxA
    · exact absurd rfl hxu
  have hu_pos_wt : 0 < cubeWeight u → u ∈ setClosedNeighborFinset (hypercubeGraph n) A := by
    intro w_pos
    obtain ⟨q, huq⟩ := cubeWeight_pos_iff.mp w_pos
    let x : Fin n → Bool := Function.update u q false
    have hxu_wt : cubeWeight x + 1 = cubeWeight u := cubeWeight_update_false huq
    have hxA : x ∈ A := hmin x (Or.inl (by omega))
    have hxu_adj : (hypercubeGraph n).Adj x u := by
      rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
      exact ⟨q, by simp [x, huq]⟩
    exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨x, hxA, hxu_adj⟩)
  rcases Nat.eq_or_lt_of_le hwt_u_le_v with hwt_eq | hwt_lt
  · have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (funext fun i ↦ Fin.elim0 i : u = v)
          (fun heq ↦ simplicialLt_irrefl _ (heq ▸ huv_lt))
      · exact h
    have hr_pos : 0 < cubeWeight u := by omega
    by_cases h1 : cubeWeight u = 1
    · intro y _
      exact consecutive_complementary_n2 hvA hmin (hu_pos_wt hr_pos) hwt_uv hwt_eq h1 y
    · exact consecutive_complementary_even huv_lt hcomp hmin hconsec hI_mem_A
        (hu_pos_wt hr_pos) hn_pos (by omega) hwt_eq
  · have hv_wt : cubeWeight v = cubeWeight u + 1 := by omega
    rcases Nat.eq_zero_or_pos (cubeWeight u) with hu0 | hu_pos
    · intro y _
      by_cases hyA : y ∈ A
      · exact subset_setClosedNeighborFinset (hypercubeGraph n) A hyA
      · have hy_eq_u : y = u := by
          rcases Nat.eq_zero_or_pos (cubeWeight y) with hy0 | hy1
          · exact funext fun j ↦ (cubeWeight_eq_zero_iff.mp hy0 j).trans
              (cubeWeight_eq_zero_iff.mp hu0 j).symm
          · have hwt1 : cubeWeight y = 1 := by have := cubeWeight_le y; omega
            have hy_eq_v : y = v := funext fun j ↦ by
              have h1 : ∀ k : Fin n, y k = true := by
                have huniv := Finset.eq_univ_of_card (Finset.univ.filter fun k : Fin n ↦ y k = true)
                  (by rw [← cubeWeight_def, Fintype.card_fin]; omega)
                intro k; simpa using Finset.ext_iff.mp huniv k
              have h2 : ∀ k : Fin n, v k = true := by
                have huniv := Finset.eq_univ_of_card (Finset.univ.filter fun k : Fin n ↦ v k = true)
                  (by rw [← cubeWeight_def, Fintype.card_fin]; omega)
                intro k; simpa using Finset.ext_iff.mp huniv k
              exact (h1 j).trans (h2 j).symm
            exact absurd (hy_eq_v ▸ hvA) hyA
        rw [hy_eq_u]
        let i0 : Fin n := ⟨0, by omega⟩
        have hvu_adj : (hypercubeGraph n).Adj v u := by
          rw [hypercubeGraph_adj_iff_exists_update_not]
          refine ⟨i0, funext fun j ↦ ?_⟩
          have hji0 : j = i0 := Fin.ext (by omega)
          rw [hji0]
          have hvj : v i0 = true := by
            by_contra hf
            have hvf : v i0 = false := Bool.eq_false_iff.mpr hf
            have hv0 : cubeWeight v = 0 := cubeWeight_eq_zero_iff.mpr fun k ↦ by
              have hki0 : k = i0 := Fin.ext (by omega)
              rwa [hki0]
            omega
          have huj : u i0 = false := cubeWeight_eq_zero_iff.mp hu0 i0
          simp [hvj, huj]
        exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨v, hvA, hvu_adj⟩)
    · exact consecutive_complementary_odd_pos hvA huv_lt hmin hmax hconsec hI_mem_A
        (hu_pos_wt hu_pos) hv_wt hu_pos

private theorem compressed_minimizer_exists {n k : ℕ}
    (A_orig : Finset (Fin (n + 1) → Bool)) (hA_orig : A_orig.card = k)
    (hih : ∀ {m : ℕ}, m ≤ 2 ^ n → ∀ {B : Finset (Fin n → Bool)}, B.card = m →
      #(setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n m)) ≤
        #(setClosedNeighborFinset (hypercubeGraph n) B)) :
    ∃ A : Finset (Fin (n + 1) → Bool), A.card = k ∧
      #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A) ≤
        #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A_orig) ∧
      (∀ i : Fin (n + 1), compressFinset i A = A) := by
  let C : Finset (Finset (Fin (n + 1) → Bool)) := Finset.univ.filter fun B ↦ B.card = k
  have hC_orig : A_orig ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_orig⟩
  obtain ⟨A₀, hA₀C, hA₀_min⟩ := Finset.exists_min_image C
    (fun B ↦ #(setClosedNeighborFinset (hypercubeGraph (n + 1)) B)) ⟨A_orig, hC_orig⟩
  let C₀ : Finset (Finset (Fin (n + 1) → Bool)) :=
    C.filter fun B ↦ #(setClosedNeighborFinset (hypercubeGraph (n + 1)) B) =
      #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A₀)
  have hA₀C₀ : A₀ ∈ C₀ := Finset.mem_filter.mpr ⟨hA₀C, rfl⟩
  obtain ⟨A, hAC₀, hA_min⟩ := Finset.exists_min_image C₀ simplicialWeightSum ⟨A₀, hA₀C₀⟩
  have hAC : A ∈ C := (Finset.mem_filter.mp hAC₀).1
  have hA_card : A.card = k := (Finset.mem_filter.mp hAC).2
  have hA_nb_le : #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A) ≤
      #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A_orig) := by
    rw [(Finset.mem_filter.mp hAC₀).2]
    exact hA₀_min A_orig hC_orig
  refine ⟨A, hA_card, hA_nb_le, fun i ↦ ?_⟩
  let A' := compressFinset i A
  have hA'C : A' ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (card_compressFinset i A).trans hA_card⟩
  have hnb_slice_le : ∀ b : Bool,
      #(sliceFinset i b (setClosedNeighborFinset (hypercubeGraph (n + 1)) A')) ≤
        #(sliceFinset i b (setClosedNeighborFinset (hypercubeGraph (n + 1)) A)) := by
    intro b
    rw [sliceFinset_setClosedNeighborFinset, sliceFinset_setClosedNeighborFinset,
      sliceFinset_compressFinset, sliceFinset_compressFinset]
    let k_b := (sliceFinset i b A).card
    let k_nb := (sliceFinset i (!b) A).card
    have hk_b : k_b ≤ 2 ^ n := by
      calc
        k_b ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    have hk_nb : k_nb ≤ 2 ^ n := by
      calc
        k_nb ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    let N_I := setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n k_b)
    let I_nb := simplicialSegment n k_nb
    have hN_I_seg : N_I = simplicialSegment n N_I.card :=
      setClosedNeighborFinset_simplicialSegment n k_b
    have hunion_card : #(N_I ∪ I_nb) = max N_I.card k_nb := by
      rcases le_total N_I.card k_nb with hle | hle
      · have hsub : N_I ⊆ I_nb := by rw [hN_I_seg]; exact simplicialSegment_mono hle
        rw [Finset.union_eq_right.mpr hsub, card_simplicialSegment hk_nb, max_eq_right hle]
      · have hsub : I_nb ⊆ N_I := by rw [hN_I_seg]; exact simplicialSegment_mono hle
        rw [Finset.union_eq_left.mpr hsub, max_eq_left hle]
    have hih' : N_I.card ≤ #(setClosedNeighborFinset (hypercubeGraph n) (sliceFinset i b A)) :=
      hih hk_b rfl
    have hRHS_ge : max N_I.card k_nb ≤
        #(setClosedNeighborFinset (hypercubeGraph n) (sliceFinset i b A) ∪ sliceFinset i (!b) A) :=
      max_le (hih'.trans (Finset.card_le_card Finset.subset_union_left))
        (Finset.card_le_card Finset.subset_union_right)
    exact hunion_card ▸ hRHS_ge
  have hnb_A'_le : #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A') ≤
      #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A) := by
    rw [← card_sliceFinset_false_add_true i (setClosedNeighborFinset (hypercubeGraph (n + 1)) A'),
      ← card_sliceFinset_false_add_true i (setClosedNeighborFinset (hypercubeGraph (n + 1)) A)]
    exact Nat.add_le_add (hnb_slice_le false) (hnb_slice_le true)
  have hnb_A'_eq : #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A') =
      #(setClosedNeighborFinset (hypercubeGraph (n + 1)) A₀) := by
    have hmin := hA₀_min A' hA'C
    have hAeq := (Finset.mem_filter.mp hAC₀).2
    omega
  have hA'C₀ : A' ∈ C₀ := Finset.mem_filter.mpr ⟨hA'C, hnb_A'_eq⟩
  have hw_le := simplicialWeightSum_compressFinset_le i A
  have hw_ge := hA_min A' hA'C₀
  exact hw_le.2 (le_antisymm hw_le.1 hw_ge)

/-- **Harper's vertex-isoperimetric theorem** (closed-neighborhood form): among all `k`-element
subsets `A` of `hypercubeGraph n`, the initial simplicial segment `simplicialSegment n k` has
minimum closed-neighborhood cardinality. -/
theorem card_setClosedNeighborFinset_simplicialSegment_le :
    ∀ {n k : ℕ}, k ≤ 2 ^ n → ∀ {A : Finset (Fin n → Bool)}, A.card = k →
      #(setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n k)) ≤
        #(setClosedNeighborFinset (hypercubeGraph n) A)
  | 0, k, hk, A, hAcard => by
    have hpow : 2 ^ 0 = 1 := rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hpow ▸ hk) with rfl | rfl
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp hAcard
      simp [hA0]
    · have hA1 : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hAcard)
      have hI1 : simplicialSegment 0 1 = Finset.univ := simplicialSegment_two_pow 0
      rw [hA1, hI1]
  | n + 1, k, _hk, A_orig, hA_orig => by
    obtain ⟨A, hA_card, hA_nb_le, hcompressed⟩ := compressed_minimizer_exists A_orig hA_orig
      (fun {_} hm {_} hB ↦ card_setClosedNeighborFinset_simplicialSegment_le hm hB)
    by_cases hdown : ∀ ⦃x y : Fin (n + 1) → Bool⦄, x ∈ A → simplicialLe y x → y ∈ A
    · have hA_eq := hA_card ▸ simplicialSegment_eq_of_downwardClosed hdown
      exact hA_eq ▸ hA_nb_le
    · have hA_ne_univ : (Finset.univ \ A).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        have huniv : A = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) he
        exact hdown fun x y _ _ ↦ huniv ▸ Finset.mem_univ y
      have hA_ne : A.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        exact hdown fun x y hx _ ↦ by simp [he] at hx
      obtain ⟨u, hu_sdiff, hu_min⟩ := Finset.exists_min_image (Finset.univ \ A) simplicialIndex
        hA_ne_univ
      obtain ⟨v, hvA, hv_max⟩ := Finset.exists_max_image A simplicialIndex hA_ne
      have huA : u ∉ A := (Finset.mem_sdiff.mp hu_sdiff).2
      have huv_lt : simplicialLt u v := by
        by_contra hnot
        have hvu_le : simplicialLe v u := not_simplicialLt_iff_simplicialLe.mp hnot
        have hvu_lt : simplicialLt v u := hvu_le.resolve_left fun heq ↦ huA (heq ▸ hvA)
        have hdown' : ∀ ⦃x y : Fin (n + 1) → Bool⦄, x ∈ A → simplicialLe y x → y ∈ A := by
          intro x y hxA hyx
          by_contra hyA
          have huy : simplicialIndex u ≤ simplicialIndex y :=
            hu_min y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩)
          have hxv : simplicialIndex x ≤ simplicialIndex v := hv_max x hxA
          have hyx_idx : simplicialIndex y ≤ simplicialIndex x := simplicialIndex_le_iff.mpr hyx
          have hvu_idx : simplicialIndex v < simplicialIndex u := simplicialIndex_lt_iff.mpr hvu_lt
          omega
        exact hdown hdown'
      have hslice_down : ∀ (i : Fin (n + 1)) (b : Bool) ⦃x y : Fin n → Bool⦄,
          x ∈ sliceFinset i b A → simplicialLe y x → y ∈ sliceFinset i b A := by
        intro i b x y hx hyx
        have hslice_eq : sliceFinset i b A = simplicialSegment n (sliceFinset i b A).card := by
          calc
            sliceFinset i b A = sliceFinset i b (compressFinset i A) := by rw [hcompressed i]
            _ = simplicialSegment n (sliceFinset i b A).card := sliceFinset_compressFinset i b A
        rw [hslice_eq] at hx ⊢
        exact isDownwardClosed_simplicialSegment hx hyx
      have hcomp : ∀ i : Fin (n + 1), v i = !(u i) := by
        intro i
        by_contra hne
        have huv_eq : u i = v i := by
          cases hui : u i <;> cases hvi : v i <;> simp_all
        let b := u i
        have hu_mem : i.removeNth u ∉ sliceFinset i b A := by
          rw [mem_sliceFinset, insertNth_removeNth_of_eq i b rfl]
          exact huA
        have hv_mem : i.removeNth v ∈ sliceFinset i b A := by
          rw [mem_sliceFinset, insertNth_removeNth_of_eq i b huv_eq.symm]
          exact hvA
        have hlt_rem : simplicialLt (i.removeNth u) (i.removeNth v) := by
          rw [← simplicialLt_insertNth_iff i b, insertNth_removeNth_of_eq i b rfl,
            insertNth_removeNth_of_eq i b huv_eq.symm]
          exact huv_lt
        exact hu_mem (hslice_down i b hv_mem (Or.inr hlt_rem))
      have hmin : ∀ w : Fin (n + 1) → Bool, simplicialLt w u → w ∈ A := by
        intro w hwu
        by_contra hwA
        have hle := hu_min w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwA⟩)
        have hlt := simplicialIndex_lt_iff.mpr hwu
        omega
      have hmax : ∀ w : Fin (n + 1) → Bool, simplicialLt v w → w ∉ A := by
        intro w hvw hwA
        have hle := hv_max w hwA
        have hlt := simplicialIndex_lt_iff.mpr hvw
        omega
      have hconsec : ∀ z : Fin (n + 1) → Bool, ¬(simplicialLt u z ∧ simplicialLt z v) := by
        rintro z ⟨huz, hzv⟩
        by_cases hzA : z ∈ A
        · have hne_zv : z ≠ fun i ↦ !(u i) := fun heq ↦
            simplicialLt_irrefl _ (heq ▸ funext hcomp ▸ hzv)
          obtain ⟨i, hzi⟩ : ∃ i, z i = u i := by
            by_contra hall
            push Not at hall
            exact hne_zv (funext fun j ↦ by
              have hnj := hall j; cases huj : u j <;> cases hzj : z j <;> simp_all)
          let b := u i
          have hu_not : i.removeNth u ∉ sliceFinset i b A := by
            rw [mem_sliceFinset, insertNth_removeNth_of_eq i b rfl]
            exact huA
          have hz_in : i.removeNth z ∈ sliceFinset i b A := by
            rw [mem_sliceFinset, insertNth_removeNth_of_eq i b hzi]
            exact hzA
          have hlt_rem : simplicialLt (i.removeNth u) (i.removeNth z) := by
            rw [← simplicialLt_insertNth_iff i b, insertNth_removeNth_of_eq i b rfl,
              insertNth_removeNth_of_eq i b hzi]
            exact huz
          exact hu_not (hslice_down i b hz_in (Or.inr hlt_rem))
        · have hne_zv : z ≠ fun i ↦ !(v i) := by
            intro heq
            have heq_u : z = u := funext fun i ↦ by
              rw [congrFun heq i, hcomp i]
              simp
            exact simplicialLt_irrefl _ (heq_u ▸ huz)
          obtain ⟨i, hzi⟩ : ∃ i, z i = v i := by
            by_contra hall
            push Not at hall
            exact hne_zv (funext fun j ↦ by
              have hnj := hall j; cases hvj : v j <;> cases hzj : z j <;> simp_all)
          let b := v i
          have hz_not : i.removeNth z ∉ sliceFinset i b A := by
            rw [mem_sliceFinset, insertNth_removeNth_of_eq i b hzi]
            exact hzA
          have hv_in : i.removeNth v ∈ sliceFinset i b A := by
            rw [mem_sliceFinset, insertNth_removeNth_of_eq i b rfl]
            exact hvA
          have hlt_rem : simplicialLt (i.removeNth z) (i.removeNth v) := by
            rw [← simplicialLt_insertNth_iff i b, insertNth_removeNth_of_eq i b hzi,
              insertNth_removeNth_of_eq i b rfl]
            exact hzv
          exact hz_not (hslice_down i b hv_in (Or.inr hlt_rem))
      let I : Finset (Fin (n + 1) → Bool) := (A.erase v) ∪ {u}
      have hI_card : I.card = k := by
        have hnot : u ∉ A.erase v := fun h ↦ huA (Finset.mem_of_mem_erase h)
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot),
          Finset.card_singleton, Finset.card_erase_of_mem hvA, hA_card]
        have hpos : 0 < k := hA_card ▸ Finset.card_pos.mpr ⟨v, hvA⟩
        omega
      have hI_down : ∀ ⦃x y : Fin (n + 1) → Bool⦄, x ∈ I → simplicialLe y x → y ∈ I := by
        intro x y hxI hyx
        rcases eq_or_ne y u with rfl | hyu
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · have hx_le_u : simplicialLe x u := by
            simp only [I, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hxI
            rcases hxI with ⟨hxv, hxA⟩ | rfl
            · by_contra hnot
              have hux : simplicialLt u x := simplicialLt_iff_not_simplicialLe.mpr hnot
              rcases simplicialLt_trichotomous x v with hxv_lt | rfl | hvx_lt
              · exact hconsec x ⟨hux, hxv_lt⟩
              · exact hxv rfl
              · exact hmax x hvx_lt hxA
            · exact Or.inl rfl
          have hy_lt_u : simplicialLt y u :=
            (simplicialLe_trans hyx hx_le_u).resolve_left hyu
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨fun hy_v ↦ simplicialLt_irrefl _ (hy_v ▸ simplicialLt_trans hy_lt_u huv_lt),
              hmin y hy_lt_u⟩)
      have hI_eq : I = simplicialSegment (n + 1) k :=
        hI_card ▸ simplicialSegment_eq_of_downwardClosed hI_down
      have hle_step := consecutive_complementary_le huA hvA huv_lt hcomp hmin hmax hconsec
      dsimp only [I] at hI_eq
      rw [hI_eq] at hle_step
      exact hle_step.trans hA_nb_le

/-- **Harper's vertex-isoperimetric theorem** (exterior-boundary form): among all `k`-element
subsets `A` of `hypercubeGraph n`, the initial simplicial segment `simplicialSegment n k` has
minimum exterior vertex boundary. -/
theorem card_setVertexBoundaryFinset_simplicialSegment_le {n k : ℕ} (hk : k ≤ 2 ^ n)
    {A : Finset (Fin n → Bool)} (hA : A.card = k) :
    #(setVertexBoundaryFinset (hypercubeGraph n) (simplicialSegment n k)) ≤
      #(setVertexBoundaryFinset (hypercubeGraph n) A) := by
  have h1 := card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset (hypercubeGraph n)
    (simplicialSegment n k)
  have h2 := card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset (hypercubeGraph n) A
  have hnb := card_setClosedNeighborFinset_simplicialSegment_le hk hA
  rw [card_simplicialSegment hk] at h1
  rw [hA] at h2
  omega

end HarperIsoperimetric

end PaperLib.SimpleGraph
