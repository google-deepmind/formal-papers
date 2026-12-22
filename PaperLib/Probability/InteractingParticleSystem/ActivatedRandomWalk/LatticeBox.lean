module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic

/-!
# Lattice Boxes, Outer Boundaries, Concentric Shells, and Outward Neighbor Maps on `ℤ^d`

Combinatorial geometry of `d`-dimensional `ℓ^∞` integer lattice boxes on `Fin d → ℤ` for all
`d : ℕ` (assuming `[NeZero d]` where a coordinate is required), reusing
`PaperLib.ProbabilityTheory.latticeSignedBasis` from
`PaperLib.Probability.RandomWalk.LatticeWalk.Basic`.

## Main declarations

In `namespace ProbabilityTheory`:
- **Nearest neighbors**: `latticeNeighbors`, `mem_latticeNeighbors_iff`, `card_latticeNeighbors`,
  `latticeNeighbors_nonempty`, `latticeNeighbors_symm`, `self_not_mem_latticeNeighbors`,
  `latticeNeighbors_add`, `latticeNeighbors_sub`.
- **`ℓ^∞` norm and boxes**: `siteInfNorm`, `siteInfNorm_zero`, `siteInfNorm_eq_zero_iff`,
  `natAbs_le_siteInfNorm`, `siteInfNorm_le_iff`, `exists_natAbs_eq_siteInfNorm`,
  `siteInfNorm_neg`, `siteInfNorm_add_latticeSignedBasis_le`,
  `abs_sub_siteInfNorm_le_one_of_mem_latticeNeighbors`, `latticeBox`, `mem_latticeBox_iff`,
  `mem_latticeBox_iff_forall_abs`, `card_latticeBox`, `zero_mem_latticeBox`,
  `latticeBox_nonempty`, `latticeBox_mono`, `two_mul_pow_le_card_latticeBox`,
  `four_mul_sq_le_card_latticeBox_two`.
- **Outer boundary & unique interior neighbor**: `latticeBoxBoundary`,
  `mem_latticeBoxBoundary_iff`, `siteInfNorm_of_mem_latticeBoxBoundary`, `card_latticeBoxBoundary`,
  `latticeBoxInteriorNeighbor`, `latticeBoxInteriorNeighbor_mem_latticeBox`,
  `latticeBoxInteriorNeighbor_mem_latticeNeighbors`,
  `mem_latticeNeighbors_latticeBoxInteriorNeighbor`,
  `eq_latticeBoxInteriorNeighbor_of_mem_latticeBox`,
  `filter_latticeBox_mem_latticeNeighbors_eq_singleton`.
- **Concentric shells & cumulative sets**: `latticeCycle`, `latticeCumulBox`, `latticeCumulAll`,
  `disjoint_latticeCycle`, `biUnion_latticeCycle_eq_latticeBox`,
  `disjoint_latticeBoxBoundary_latticeBox`, `latticeCumulBox_eq_latticeBox`,
  `card_latticeCumulBox_succ`, `latticeCumulAll_zero`, `latticeCumulAll_succ`,
  `latticeCumulAll_N_add_one`.
- **Outward backward neighbor map**: `backwardNeighbor`, `backwardNeighbor_mem_latticeNeighbors`,
  `mem_latticeNeighbors_backwardNeighbor`, `siteInfNorm_backwardNeighbor`,
  `backwardNeighbor_injective`, `backwardNeighbor_mem_latticeBoxBoundary`,
  `latticeBoxInteriorNeighbor_backwardNeighbor`, `backwardNeighbor_mem_latticeCycle_pred`,
  `eq_of_mem_latticeNeighbors_backwardNeighbor_of_siteInfNorm_le`.
- **Equivalence, entropy bounds & witnesses**: `z2EquivFin2`, `latticeBox_entropy_arith`,
  `latticeBox_entropy_const_two_le`, `latticeBox_two_witness`,
  `latticeBoxBoundary_two_mem_witness`, `backwardNeighbor_two_witness`.
-/

@[expose] public section

open PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Nearest Neighbors on `Fin d → ℤ` -/

section LatticeNeighbors

/-- The finite set of `2 * d` nearest neighbors `x ± e_i` of `x : Fin d → ℤ`. -/
def latticeNeighbors (d : ℕ) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun p : Fin d × Bool ↦ x + latticeSignedBasis d p)

/-- Definitional expansion of `latticeNeighbors`. -/
theorem latticeNeighbors_def (d : ℕ) (x : Fin d → ℤ) :
    latticeNeighbors d x =
      Finset.univ.image (fun p : Fin d × Bool ↦ x + latticeSignedBasis d p) := (rfl)

/-- Membership characterization for `latticeNeighbors d x`. -/
@[simp, grind =] theorem mem_latticeNeighbors_iff {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ latticeNeighbors d x ↔ ∃ p : Fin d × Bool, x + latticeSignedBasis d p = y := by
  simp [latticeNeighbors]

/-- Every translate `x + latticeSignedBasis d p` is a nearest neighbor of `x`. -/
theorem add_latticeSignedBasis_mem_latticeNeighbors {d : ℕ} (x : Fin d → ℤ) (p : Fin d × Bool) :
    x + latticeSignedBasis d p ∈ latticeNeighbors d x := mem_latticeNeighbors_iff.mpr ⟨p, rfl⟩

/-- Every site in `Fin d → ℤ` has exactly `2 * d` nearest neighbors. -/
@[simp, grind =] theorem card_latticeNeighbors (d : ℕ) (x : Fin d → ℤ) :
    (latticeNeighbors d x).card = 2 * d := by
  rw [latticeNeighbors, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, mul_comm]
  · exact fun _ _ hpq ↦ latticeSignedBasis_injective d (add_left_cancel hpq)

/-- In dimension `d ≥ 1`, every site has at least one nearest neighbor. -/
theorem latticeNeighbors_nonempty (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (latticeNeighbors d x).Nonempty :=
  ⟨x + latticeSignedBasis d (0, true), add_latticeSignedBasis_mem_latticeNeighbors x (0, true)⟩

/-- Nearest-neighbor adjacency on `Fin d → ℤ` is symmetric. -/
theorem latticeNeighbors_symm {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ latticeNeighbors d x ↔ x ∈ latticeNeighbors d y := by
  have h : ∀ u v : Fin d → ℤ, v ∈ latticeNeighbors d u → u ∈ latticeNeighbors d v := by
    intro u v huv; rcases mem_latticeNeighbors_iff.mp huv with ⟨p, rfl⟩
    exact mem_latticeNeighbors_iff.mpr ⟨(p.1, !p.2), by rw [← neg_latticeSignedBasis]; abel⟩
  exact ⟨h x y, h y x⟩

/-- No site is a nearest neighbor of itself. -/
theorem self_not_mem_latticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    x ∉ latticeNeighbors d x := by
  intro hx; rcases mem_latticeNeighbors_iff.mp hx with ⟨⟨i, b⟩, h⟩
  have hi : (x + latticeSignedBasis d (i, b)) i = x i := congrFun h i
  simp only [Pi.add_apply, latticeSignedBasis_apply, ↓reduceIte] at hi
  cases b <;> simp at hi

/-- Nearest neighbors commute with right translation by `v`. -/
theorem latticeNeighbors_add (d : ℕ) (x v : Fin d → ℤ) :
    latticeNeighbors d (x + v) = (latticeNeighbors d x).image (· + v) := by
  ext y; simp only [mem_latticeNeighbors_iff, Finset.mem_image]
  exact ⟨fun ⟨p, h⟩ ↦ ⟨x + latticeSignedBasis d p, ⟨p, rfl⟩, by rw [← h]; abel⟩,
    fun ⟨_, ⟨p, rfl⟩, h⟩ ↦ ⟨p, by rw [← h]; abel⟩⟩

/-- Nearest neighbors commute with right translation by `-v`. -/
theorem latticeNeighbors_sub (d : ℕ) (x v : Fin d → ℤ) :
    latticeNeighbors d (x - v) = (latticeNeighbors d x).image (· - v) := by
  simpa [sub_eq_add_neg] using latticeNeighbors_add d x (-v)

end LatticeNeighbors

/-! ### 2. The `ℓ^∞` Lattice Norm and Finite Boxes -/

section SiteInfNormAndBox

/-- The `ℓ^∞` lattice norm `max_i |x i|` on `Fin d → ℤ` (valued in `ℕ`). -/
def siteInfNorm {d : ℕ} (x : Fin d → ℤ) : ℕ := Finset.univ.sup (fun i ↦ (x i).natAbs)

/-- Definitional expansion of `siteInfNorm`. -/
theorem siteInfNorm_def {d : ℕ} (x : Fin d → ℤ) :
    siteInfNorm x = Finset.univ.sup (fun i ↦ (x i).natAbs) := (rfl)

/-- The `ℓ^∞` norm of the origin is `0`. -/
@[simp, grind =] theorem siteInfNorm_zero {d : ℕ} : siteInfNorm (0 : Fin d → ℤ) = 0 := by
  simp [siteInfNorm]

/-- Each coordinate's absolute value is bounded above by `siteInfNorm x`. -/
theorem natAbs_le_siteInfNorm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (x i).natAbs ≤ siteInfNorm x := Finset.le_sup (f := fun j ↦ (x j).natAbs) (Finset.mem_univ i)

/-- `siteInfNorm x ≤ n` if and only if every coordinate satisfies `(x i).natAbs ≤ n`. -/
theorem siteInfNorm_le_iff {d : ℕ} {x : Fin d → ℤ} {n : ℕ} :
    siteInfNorm x ≤ n ↔ ∀ i : Fin d, (x i).natAbs ≤ n := by simp [siteInfNorm]

/-- The `ℓ^∞` norm vanishes if and only if the site is `0`. -/
@[simp] theorem siteInfNorm_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} : siteInfNorm x = 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun i ↦ Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h ▸ natAbs_le_siteInfNorm x i)),
    fun h ↦ h ▸ siteInfNorm_zero⟩

/-- In dimension `d ≥ 1`, some coordinate attains `siteInfNorm x`. -/
theorem exists_natAbs_eq_siteInfNorm {d : ℕ} [NeZero d] (x : Fin d → ℤ) :
    ∃ i : Fin d, (x i).natAbs = siteInfNorm x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j ↦ (x j).natAbs)
  ⟨i, hi.symm⟩

/-- Negation preserves the `ℓ^∞` norm. -/
@[simp, grind =] theorem siteInfNorm_neg {d : ℕ} (x : Fin d → ℤ) :
    siteInfNorm (-x) = siteInfNorm x := by simp [siteInfNorm, Int.natAbs_neg]

/-- Stepping by a signed basis vector increases `siteInfNorm` by at most `1`. -/
theorem siteInfNorm_add_latticeSignedBasis_le {d : ℕ} (x : Fin d → ℤ) (p : Fin d × Bool) :
    siteInfNorm (x + latticeSignedBasis d p) ≤ siteInfNorm x + 1 := by
  rw [siteInfNorm_le_iff]; intro j
  have hj : (x j).natAbs ≤ siteInfNorm x := natAbs_le_siteInfNorm x j
  by_cases hji : j = p.1
  · subst hji; simp only [Pi.add_apply, latticeSignedBasis_apply, ↓reduceIte]
    cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  · simp only [Pi.add_apply, latticeSignedBasis_apply, hji, ↓reduceIte, add_zero]; omega

/-- Any nearest neighbor of `x` has `ℓ^∞` norm at most `siteInfNorm x + 1`. -/
theorem siteInfNorm_le_add_one_of_mem_latticeNeighbors {d : ℕ} {x y : Fin d → ℤ}
    (hxy : y ∈ latticeNeighbors d x) : siteInfNorm y ≤ siteInfNorm x + 1 := by
  rcases mem_latticeNeighbors_iff.mp hxy with ⟨p, rfl⟩
  exact siteInfNorm_add_latticeSignedBasis_le x p

/-- Nearest neighbors differ in `ℓ^∞` norm by at most `1`. -/
theorem abs_sub_siteInfNorm_le_one_of_mem_latticeNeighbors {d : ℕ} {x y : Fin d → ℤ}
    (hxy : y ∈ latticeNeighbors d x) : |(siteInfNorm y : ℤ) - (siteInfNorm x : ℤ)| ≤ 1 := by
  have h1 := siteInfNorm_le_add_one_of_mem_latticeNeighbors hxy
  have h2 := siteInfNorm_le_add_one_of_mem_latticeNeighbors (latticeNeighbors_symm.mp hxy)
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The finite `ℓ^∞` lattice box `[-N, N]^d` in `Fin d → ℤ`. -/
def latticeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N)

/-- Definitional expansion of `latticeBox`. -/
theorem latticeBox_def (d N : ℕ) :
    latticeBox d N = Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N) := (rfl)

/-- Membership in `latticeBox d N` is equivalent to `siteInfNorm x ≤ N`. -/
@[simp, grind =] theorem mem_latticeBox_iff {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBox d N ↔ siteInfNorm x ≤ N := by
  rw [latticeBox, Fintype.mem_piFinset, siteInfNorm_le_iff]
  exact forall_congr' fun i ↦ by rw [Finset.mem_Icc]; omega

/-- Membership in `latticeBox d N` in terms of coordinatewise integer absolute values. -/
theorem mem_latticeBox_iff_forall_abs {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBox d N ↔ ∀ i : Fin d, |x i| ≤ (N : ℤ) := by
  rw [latticeBox, Fintype.mem_piFinset]; exact forall_congr' fun _ ↦ by rw [Finset.mem_Icc, abs_le]

/-- Cardinality of the `d`-dimensional box `[-N, N]^d` is `(2 * N + 1) ^ d`. -/
@[simp, grind =] theorem card_latticeBox (d N : ℕ) : (latticeBox d N).card = (2 * N + 1) ^ d := by
  rw [latticeBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Int.card_Icc]; omega

/-- The origin lies in every `latticeBox d N`. -/
theorem zero_mem_latticeBox (d N : ℕ) : (0 : Fin d → ℤ) ∈ latticeBox d N :=
  mem_latticeBox_iff.mpr (siteInfNorm_zero.symm ▸ Nat.zero_le N)

/-- Every lattice box `latticeBox d N` is nonempty. -/
theorem latticeBox_nonempty (d N : ℕ) : (latticeBox d N).Nonempty := ⟨0, zero_mem_latticeBox d N⟩

/-- Monotonicity of `latticeBox d N` in the radius `N`. -/
theorem latticeBox_mono {d M N : ℕ} (h : M ≤ N) : latticeBox d M ⊆ latticeBox d N :=
  fun _ hx ↦ mem_latticeBox_iff.mpr ((mem_latticeBox_iff.mp hx).trans h)

/-- Lower bound `(2 * N) ^ d ≤ (latticeBox d N).card`. -/
theorem two_mul_pow_le_card_latticeBox (d N : ℕ) : (2 * N) ^ d ≤ (latticeBox d N).card := by
  rw [card_latticeBox]; exact Nat.pow_le_pow_left (Nat.le_succ (2 * N)) d

/-- Lower bound `4 * N ^ 2 ≤ (latticeBox 2 N).card` in dimension `2`. -/
theorem four_mul_sq_le_card_latticeBox_two (N : ℕ) : 4 * N ^ 2 ≤ (latticeBox 2 N).card :=
  calc 4 * N ^ 2 = (2 * N) ^ 2 := by ring
    _ ≤ (latticeBox 2 N).card := two_mul_pow_le_card_latticeBox 2 N

end SiteInfNormAndBox

/-! ### 3. Outer Boundary and Unique Interior Neighbor -/

section Boundary

/-- The outer vertex boundary `∂B_N` of `latticeBox d N`: sites outside `latticeBox d N` that are
nearest neighbors of at least one site in `latticeBox d N`. -/
def latticeBoxBoundary (d N : ℕ) : Finset (Fin d → ℤ) :=
  ((latticeBox d N).biUnion (latticeNeighbors d)).filter (· ∉ latticeBox d N)

/-- Definitional expansion of `latticeBoxBoundary`. -/
theorem latticeBoxBoundary_def (d N : ℕ) :
    latticeBoxBoundary d N =
      ((latticeBox d N).biUnion (latticeNeighbors d)).filter (· ∉ latticeBox d N) := (rfl)

/-- Helper: stepping inward from `z` at coordinate `i` as a signed basis vector. -/
private lemma single_inward_eq_signedBasis {d : ℕ} (i : Fin d) (c : ℤ) :
    Pi.single i (if 0 ≤ c then (-1 : ℤ) else 1) = latticeSignedBasis d (i, decide (c < 0)) := by
  ext j; by_cases hji : j = i
  · subst hji; by_cases hc : 0 ≤ c
    · simp [hc, show ¬ (c < 0) by omega]
    · simp [hc, show c < 0 by omega]
  · simp [hji]

/-- A site `z` lies in `latticeBoxBoundary d N` if and only if exactly one coordinate has
`(z i).natAbs = N + 1` and all other coordinates satisfy `(z j).natAbs ≤ N`. -/
theorem mem_latticeBoxBoundary_iff {d N : ℕ} {z : Fin d → ℤ} :
    z ∈ latticeBoxBoundary d N ↔
      ∃ i : Fin d, (z i).natAbs = N + 1 ∧ ∀ j ≠ i, (z j).natAbs ≤ N := by
  rw [latticeBoxBoundary, Finset.mem_filter, Finset.mem_biUnion]; constructor
  · rintro ⟨⟨x, hx, hxz⟩, hz_out⟩
    rw [mem_latticeBox_iff, siteInfNorm_le_iff] at hx
    rcases mem_latticeNeighbors_iff.mp hxz with ⟨⟨i, b⟩, rfl⟩
    have hj_le : ∀ j ≠ i, ((x + latticeSignedBasis d (i, b)) j).natAbs ≤ N :=
      fun j hji ↦ by simpa [hji] using hx j
    refine ⟨i, ?_, hj_le⟩
    have hgt : ¬ ((x + latticeSignedBasis d (i, b)) i).natAbs ≤ N := fun hi ↦ hz_out <|
      mem_latticeBox_iff.mpr <| siteInfNorm_le_iff.mpr fun j ↦
        if hji : j = i then hji ▸ hi else hj_le j hji
    have hxi := hx i
    simp only [Pi.add_apply, latticeSignedBasis_apply, ↓reduceIte] at hgt ⊢
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hgt ⊢ <;> omega
  · rintro ⟨i, hi, hj⟩
    refine ⟨⟨z + Pi.single i (if 0 ≤ z i then -1 else 1), ?_, ?_⟩, fun hz_in ↦ ?_⟩
    · rw [mem_latticeBox_iff, siteInfNorm_le_iff]; intro j
      by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; split_ifs <;> omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hj j hji
    · rw [← latticeNeighbors_symm, single_inward_eq_signedBasis]
      exact add_latticeSignedBasis_mem_latticeNeighbors z (i, decide (z i < 0))
    · have := (siteInfNorm_le_iff.mp (mem_latticeBox_iff.mp hz_in)) i; omega

/-- Every site on `latticeBoxBoundary d N` has `ℓ^∞` norm equal to `N + 1`. -/
theorem siteInfNorm_of_mem_latticeBoxBoundary {d N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxBoundary d N) : siteInfNorm z = N + 1 := by
  rcases mem_latticeBoxBoundary_iff.mp hz with ⟨i, hi, hj⟩
  exact le_antisymm (siteInfNorm_le_iff.mpr fun j ↦
    if hji : j = i then (hji ▸ hi).le else (hj j hji).trans (Nat.le_succ N))
    (hi ▸ natAbs_le_siteInfNorm z i)

/-- The outer boundary `latticeBoxBoundary d N` has cardinality `2 * d * (2 * N + 1) ^ (d - 1)`. -/
@[simp, grind =] theorem card_latticeBoxBoundary (d N : ℕ) :
    (latticeBoxBoundary d N).card = 2 * d * (2 * N + 1) ^ (d - 1) := by
  let face : Fin d × Bool → Finset (Fin d → ℤ) := fun p ↦ Fintype.piFinset fun j : Fin d ↦
    if j = p.1 then {if p.2 then (N + 1 : ℤ) else -((N + 1 : ℤ))} else Finset.Icc (-(N : ℤ)) N
  have hmem_face (p : Fin d × Bool) (z : Fin d → ℤ) :
      z ∈ face p ↔ z p.1 = (if p.2 then (N + 1 : ℤ) else -((N + 1 : ℤ))) ∧
        ∀ j ≠ p.1, (z j).natAbs ≤ N := by
    simp only [face, Fintype.mem_piFinset]
    refine ⟨fun h ↦ ⟨by simpa using h p.1, fun j hj ↦ ?_⟩, fun ⟨hp, hj⟩ j ↦ ?_⟩
    · have hj' := h j; simp only [hj, ↓reduceIte, Finset.mem_Icc] at hj'; omega
    · by_cases hjp : j = p.1
      · subst hjp; simpa using hp
      · simp only [hjp, ↓reduceIte, Finset.mem_Icc]; have := hj j hjp; omega
  have heq : latticeBoxBoundary d N = Finset.univ.biUnion face := by
    ext z; rw [mem_latticeBoxBoundary_iff, Finset.mem_biUnion]
    refine ⟨fun ⟨i, hi, hj⟩ ↦ ⟨(i, decide (0 ≤ z i)), Finset.mem_univ _,
      (hmem_face _ _).mpr ⟨by by_cases hpos : 0 ≤ z i <;> simp [hpos] <;> omega, hj⟩⟩, ?_⟩
    rintro ⟨⟨i, b⟩, _, hzf⟩; rcases (hmem_face (i, b) z).mp hzf with ⟨hp, hj⟩
    exact ⟨i, by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hp <;> omega, hj⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d × Bool)) face := by
    rintro ⟨ip, bp⟩ _ ⟨iq, bq⟩ _ hpq; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hzp hzq
    rcases (hmem_face (ip, bp) z).mp hzp with ⟨hp1, _⟩
    rcases (hmem_face (iq, bq) z).mp hzq with ⟨hq1, hq2⟩
    have hi : ip = iq := by
      by_contra hne; have := hq2 ip hne
      cases bp <;> simp only [↓reduceIte, Bool.false_eq_true] at hp1 <;> omega
    subst hi
    have hb : bp = bq := by
      cases bp <;> cases bq <;> simp only [↓reduceIte, Bool.false_eq_true] at hp1 hq1 <;>
        first | rfl | omega
    exact hpq (Prod.ext rfl hb)
  have hcard_face (p : Fin d × Bool) : (face p).card = (2 * N + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset]
    have hprod : ∀ j : Fin d,
        (if j = p.1 then ({if p.2 then (N + 1 : ℤ) else -((N + 1 : ℤ))} : Finset ℤ)
          else Finset.Icc (-(N : ℤ)) N).card = if j = p.1 then 1 else 2 * N + 1 := fun j ↦ by
      by_cases hj : j = p.1 <;> simp [hj, Int.card_Icc]; omega
    simp_rw [hprod]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      show Finset.univ.filter (fun j : Fin d ↦ ¬ j = p.1) = Finset.univ.erase p.1 by ext; simp,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [heq, Finset.card_biUnion hdisj]
  simp only [hcard_face, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul]; ring

/-- For `z : Fin d → ℤ` having some coordinate `i` with `(z i).natAbs = N + 1`, steps inward along
the smallest such coordinate `i` by `-sign(z i) e_i`, defaulting to `0` if no such coordinate
exists. On `latticeBoxBoundary d N`, this is the unique neighbor of `z` inside `latticeBox d N`. -/
def latticeBoxInteriorNeighbor (d N : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  if h : ∃ i : Fin d, (z i).natAbs = N + 1 then
    let i := Fin.find (fun i : Fin d ↦ (z i).natAbs = N + 1) h
    z + Pi.single i (if 0 ≤ z i then -1 else 1)
  else 0

/-- Definitional expansion of `latticeBoxInteriorNeighbor`. -/
theorem latticeBoxInteriorNeighbor_def (d N : ℕ) (z : Fin d → ℤ) :
    latticeBoxInteriorNeighbor d N z =
      if h : ∃ i : Fin d, (z i).natAbs = N + 1 then
        let i := Fin.find (fun i : Fin d ↦ (z i).natAbs = N + 1) h
        z + Pi.single i (if 0 ≤ z i then -1 else 1)
      else 0 := (rfl)

/-- Helper evaluating `latticeBoxInteriorNeighbor` at the unique boundary coordinate `i`. -/
private lemma latticeBoxInteriorNeighbor_eq_of_coord {d N : ℕ} {z : Fin d → ℤ} {i : Fin d}
    (hi : (z i).natAbs = N + 1) (hj : ∀ j ≠ i, (z j).natAbs ≤ N) :
    latticeBoxInteriorNeighbor d N z = z + Pi.single i (if 0 ≤ z i then -1 else 1) := by
  have hex : ∃ k : Fin d, (z k).natAbs = N + 1 := ⟨i, hi⟩
  have hfind : Fin.find (fun k : Fin d ↦ (z k).natAbs = N + 1) hex = i :=
    (Fin.find_eq_iff hex).mpr ⟨hi, fun j hlt ↦ by have := hj j (Fin.ne_of_lt hlt); omega⟩
  simp only [latticeBoxInteriorNeighbor, dite_eq_left, hex, hfind]

/-- On `latticeBoxBoundary d N`, `latticeBoxInteriorNeighbor d N z` lies in `latticeBox d N`. -/
theorem latticeBoxInteriorNeighbor_mem_latticeBox {d N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxBoundary d N) : latticeBoxInteriorNeighbor d N z ∈ latticeBox d N := by
  rcases mem_latticeBoxBoundary_iff.mp hz with ⟨i, hi, hj⟩
  rw [latticeBoxInteriorNeighbor_eq_of_coord hi hj, mem_latticeBox_iff, siteInfNorm_le_iff]
  intro j; by_cases hji : j = i
  · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; split_ifs <;> omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hj j hji

/-- On `latticeBoxBoundary d N`, `latticeBoxInteriorNeighbor d N z` is a nearest neighbor of `z`. -/
theorem latticeBoxInteriorNeighbor_mem_latticeNeighbors {d N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxBoundary d N) :
    latticeBoxInteriorNeighbor d N z ∈ latticeNeighbors d z := by
  rcases mem_latticeBoxBoundary_iff.mp hz with ⟨i, hi, hj⟩
  rw [latticeBoxInteriorNeighbor_eq_of_coord hi hj, single_inward_eq_signedBasis]
  exact add_latticeSignedBasis_mem_latticeNeighbors z (i, decide (z i < 0))

/-- On `latticeBoxBoundary d N`, `z` is a nearest neighbor of `latticeBoxInteriorNeighbor d N z`. -/
theorem mem_latticeNeighbors_latticeBoxInteriorNeighbor {d N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxBoundary d N) :
    z ∈ latticeNeighbors d (latticeBoxInteriorNeighbor d N z) :=
  latticeNeighbors_symm.mp (latticeBoxInteriorNeighbor_mem_latticeNeighbors hz)

/-- Uniqueness of the interior neighbor: every `y ∈ latticeBox d N` adjacent to
`z ∈ latticeBoxBoundary d N` equals `latticeBoxInteriorNeighbor d N z`. -/
theorem eq_latticeBoxInteriorNeighbor_of_mem_latticeBox {d N : ℕ} {z y : Fin d → ℤ}
    (hz : z ∈ latticeBoxBoundary d N) (hy : y ∈ latticeBox d N)
    (hzy : z ∈ latticeNeighbors d y) : y = latticeBoxInteriorNeighbor d N z := by
  rcases mem_latticeBoxBoundary_iff.mp hz with ⟨i, hi, hj⟩
  rw [latticeBoxInteriorNeighbor_eq_of_coord hi hj]
  rcases mem_latticeNeighbors_iff.mp hzy with ⟨⟨k, b⟩, hzk⟩
  have hy_le : ∀ j : Fin d, (y j).natAbs ≤ N := siteInfNorm_le_iff.mp (mem_latticeBox_iff.mp hy)
  have hki : k = i := by
    by_contra hne
    have hzi : z i = y i := by simpa [Ne.symm hne] using (congrFun hzk i).symm
    have := hy_le i; omega
  subst hki; ext j; by_cases hji : j = k
  · subst hji
    have hzk' : y j + (if b then (1 : ℤ) else -1) = z j := by simpa using congrFun hzk j
    have hyj := hy_le j; simp only [Pi.add_apply, Pi.single_eq_same]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hzk' <;> split_ifs <;> omega
  · have hzk' : y j = z j := by simpa [hji] using congrFun hzk j
    simp [hji, hzk']

/-- The set of sites in `latticeBox d N` adjacent to `z ∈ latticeBoxBoundary d N` is the
singleton `{latticeBoxInteriorNeighbor d N z}`. -/
theorem filter_latticeBox_mem_latticeNeighbors_eq_singleton {d N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxBoundary d N) :
    (latticeBox d N).filter (fun y ↦ z ∈ latticeNeighbors d y) =
      {latticeBoxInteriorNeighbor d N z} := by
  ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hy, hzy⟩ ↦ eq_latticeBoxInteriorNeighbor_of_mem_latticeBox hz hy hzy,
    fun h ↦ h ▸ ⟨latticeBoxInteriorNeighbor_mem_latticeBox hz,
      mem_latticeNeighbors_latticeBoxInteriorNeighbor hz⟩⟩

end Boundary

/-! ### 4. Concentric `ℓ^∞`-Shells and Cumulative Sets -/

section Shells

/-- The `n`-th concentric `ℓ^∞`-shell (peeling inward from radius `N`):
sites in `latticeBox d N` with `siteInfNorm x = N - n`. -/
def latticeCycle (d N n : ℕ) : Finset (Fin d → ℤ) :=
  (latticeBox d N).filter (fun x ↦ siteInfNorm x = N - n)

/-- Definitional expansion of `latticeCycle`. -/
theorem latticeCycle_def (d N n : ℕ) :
    latticeCycle d N n = (latticeBox d N).filter (fun x ↦ siteInfNorm x = N - n) := (rfl)

/-- Membership in `latticeCycle d N n` is equivalent to `siteInfNorm x = N - n`. -/
@[simp, grind =] theorem mem_latticeCycle_iff {d N n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeCycle d N n ↔ siteInfNorm x = N - n := by
  rw [latticeCycle, Finset.mem_filter, mem_latticeBox_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Nat.sub_le N n, h⟩⟩

/-- Distinct shells `C_m` and `C_n` with `m, n ≤ N` are disjoint. -/
theorem disjoint_latticeCycle {d N m n : ℕ} (hm : m ≤ N) (hn : n ≤ N) (hmn : m ≠ n) :
    Disjoint (latticeCycle d N m) (latticeCycle d N n) :=
  Finset.disjoint_left.mpr fun _ hm' hn' ↦ by
    rw [mem_latticeCycle_iff] at hm' hn'; omega

/-- The concentric shells `C_0, …, C_N` partition `latticeBox d N`. -/
theorem biUnion_latticeCycle_eq_latticeBox (d N : ℕ) :
    (Finset.range (N + 1)).biUnion (latticeCycle d N) = latticeBox d N := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_range, mem_latticeCycle_iff, mem_latticeBox_iff]
  exact ⟨fun ⟨_, _, hi⟩ ↦ by omega, fun hx ↦ ⟨N - siteInfNorm x, by omega, by omega⟩⟩

/-- The outer boundary `∂B_N` is disjoint from `latticeBox d N`. -/
theorem disjoint_latticeBoxBoundary_latticeBox (d N : ℕ) :
    Disjoint (latticeBoxBoundary d N) (latticeBox d N) :=
  Finset.disjoint_left.mpr fun _ hxb ↦ (Finset.mem_filter.mp hxb).2

/-- Cumulative union of the first `n + 1` concentric shells: `⋃_{i=0}^n C_i`. -/
def latticeCumulBox (d N n : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.range (n + 1)).biUnion (latticeCycle d N)

/-- Definitional expansion of `latticeCumulBox`. -/
theorem latticeCumulBox_def (d N n : ℕ) :
    latticeCumulBox d N n = (Finset.range (n + 1)).biUnion (latticeCycle d N) := (rfl)

/-- Membership in `latticeCumulBox d N n` is equivalent to `N - n ≤ siteInfNorm x ≤ N`. -/
@[simp, grind =] theorem mem_latticeCumulBox_iff {d N n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeCumulBox d N n ↔ N - n ≤ siteInfNorm x ∧ siteInfNorm x ≤ N := by
  simp only [latticeCumulBox, Finset.mem_biUnion, Finset.mem_range, mem_latticeCycle_iff]
  exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨N - siteInfNorm x, by omega, by omega⟩⟩

/-- At `n = N`, `latticeCumulBox d N N` equals the full box `latticeBox d N`. -/
theorem latticeCumulBox_eq_latticeBox (d N : ℕ) : latticeCumulBox d N N = latticeBox d N :=
  biUnion_latticeCycle_eq_latticeBox d N

/-- For `n < N`, the cumulative shell `latticeCumulBox d N (n + 1)` splits disjointly into
`latticeCumulBox d N n` and `latticeCycle d N (n + 1)`. -/
theorem card_latticeCumulBox_succ {d N n : ℕ} (hn : n < N) :
    (latticeCumulBox d N (n + 1)).card =
      (latticeCumulBox d N n).card + (latticeCycle d N (n + 1)).card := by
  have hunion : latticeCumulBox d N (n + 1) = latticeCumulBox d N n ∪ latticeCycle d N (n + 1) := by
    rw [latticeCumulBox, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]; rfl
  have hdisj : Disjoint (latticeCumulBox d N n) (latticeCycle d N (n + 1)) :=
    Finset.disjoint_left.mpr fun _ hxb hxc ↦ by
      rw [mem_latticeCumulBox_iff] at hxb; rw [mem_latticeCycle_iff] at hxc; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Cumulative set `A_{n-1} = ∂B_N ∪ ⋃_{i=0}^{n-1} C_i`, indexed so that `n = 0` is `∂B_N` and
`n = N + 1` is `∂B_N ∪ B_N`. -/
def latticeCumulAll (d N n : ℕ) : Finset (Fin d → ℤ) :=
  latticeBoxBoundary d N ∪ (Finset.range n).biUnion (latticeCycle d N)

/-- Definitional expansion of `latticeCumulAll`. -/
theorem latticeCumulAll_def (d N n : ℕ) :
    latticeCumulAll d N n =
      latticeBoxBoundary d N ∪ (Finset.range n).biUnion (latticeCycle d N) := (rfl)

/-- At `n = 0`, `latticeCumulAll d N 0` is the outer boundary `latticeBoxBoundary d N`. -/
@[simp] theorem latticeCumulAll_zero (d N : ℕ) :
    latticeCumulAll d N 0 = latticeBoxBoundary d N := by simp [latticeCumulAll]

/-- Incremental recurrence for `latticeCumulAll d N (n + 1)`. -/
theorem latticeCumulAll_succ (d N n : ℕ) :
    latticeCumulAll d N (n + 1) = latticeCumulAll d N n ∪ latticeCycle d N n := by
  rw [latticeCumulAll, Finset.range_add_one, Finset.biUnion_insert,
    Finset.union_comm (latticeCycle d N n), ← Finset.union_assoc]; rfl

/-- At `n = N + 1`, `latticeCumulAll d N (N + 1)` is `∂B_N ∪ B_N`. -/
theorem latticeCumulAll_N_add_one (d N : ℕ) :
    latticeCumulAll d N (N + 1) = latticeBoxBoundary d N ∪ latticeBox d N := by
  rw [latticeCumulAll, biUnion_latticeCycle_eq_latticeBox]

end Shells

/-! ### 5. Globally Injective Outward Backward Neighbor Map -/

section BackwardNeighbor

/-- Helper: stepping outward by `Pi.single i (if 0 ≤ c then 1 else -1)` as a signed basis vector. -/
private lemma single_outward_eq_signedBasis {d : ℕ} (i : Fin d) (c : ℤ) :
    Pi.single i (if 0 ≤ c then (1 : ℤ) else -1) = latticeSignedBasis d (i, decide (0 ≤ c)) := by
  ext j; by_cases hji : j = i
  · subst hji; by_cases hc : 0 ≤ c <;> simp [hc]
  · simp [hji]

/-- The globally injective outward backward neighbor map on `Fin d → ℤ` (`[NeZero d]`). At `y = 0`
it returns `Pi.single 0 1`; in general it selects the smallest coordinate `i : Fin d` attaining
`(y i).natAbs = siteInfNorm y` and steps outward by `± e_i` (adding `+1` if `0 ≤ y i`, and `-1`
if `y i < 0`). -/
def backwardNeighbor (d : ℕ) [NeZero d] (y : Fin d → ℤ) : Fin d → ℤ :=
  let i := Fin.find (fun j : Fin d ↦ (y j).natAbs = siteInfNorm y) (exists_natAbs_eq_siteInfNorm y)
  y + Pi.single i (if 0 ≤ y i then 1 else -1)

/-- Definitional expansion of `backwardNeighbor`. -/
theorem backwardNeighbor_def (d : ℕ) [NeZero d] (y : Fin d → ℤ) :
    backwardNeighbor d y =
      let i := Fin.find (fun j : Fin d ↦ (y j).natAbs = siteInfNorm y)
        (exists_natAbs_eq_siteInfNorm y)
      y + Pi.single i (if 0 ≤ y i then 1 else -1) := (rfl)

/-- Helper evaluating `backwardNeighbor` when `i` is explicitly the smallest maximal coordinate. -/
private lemma backwardNeighbor_eq_of_coord {d : ℕ} [NeZero d] {y : Fin d → ℤ} {i : Fin d}
    (hi : (y i).natAbs = siteInfNorm y) (hmin : ∀ j < i, (y j).natAbs ≠ siteInfNorm y) :
    backwardNeighbor d y = y + Pi.single i (if 0 ≤ y i then 1 else -1) := by
  have hfind : Fin.find (fun j : Fin d ↦ (y j).natAbs = siteInfNorm y)
      (exists_natAbs_eq_siteInfNorm y) = i := (Fin.find_eq_iff _).mpr ⟨hi, hmin⟩
  simp only [backwardNeighbor, hfind]

/-- At the origin, `backwardNeighbor d 0 = Pi.single 0 1`. -/
@[simp] theorem backwardNeighbor_zero (d : ℕ) [NeZero d] :
    backwardNeighbor d 0 = Pi.single (0 : Fin d) 1 := by
  rw [backwardNeighbor_eq_of_coord (i := 0) (by simp) (fun j hj ↦ absurd hj (Fin.not_lt_zero j))]
  simp

/-- `backwardNeighbor d y` is a nearest neighbor of `y`. -/
theorem backwardNeighbor_mem_latticeNeighbors (d : ℕ) [NeZero d] (y : Fin d → ℤ) :
    backwardNeighbor d y ∈ latticeNeighbors d y := by
  dsimp only [backwardNeighbor]
  rw [single_outward_eq_signedBasis]
  exact add_latticeSignedBasis_mem_latticeNeighbors y _

/-- `y` is a nearest neighbor of `backwardNeighbor d y`. -/
theorem mem_latticeNeighbors_backwardNeighbor (d : ℕ) [NeZero d] (y : Fin d → ℤ) :
    y ∈ latticeNeighbors d (backwardNeighbor d y) :=
  latticeNeighbors_symm.mp (backwardNeighbor_mem_latticeNeighbors d y)

/-- `backwardNeighbor d y` lies on the outer boundary of `latticeBox d (siteInfNorm y)`. -/
private lemma backwardNeighbor_mem_latticeBoxBoundary_self {d : ℕ} [NeZero d] (y : Fin d → ℤ) :
    backwardNeighbor d y ∈ latticeBoxBoundary d (siteInfNorm y) := by
  set i := Fin.find (fun j : Fin d ↦ (y j).natAbs = siteInfNorm y) (exists_natAbs_eq_siteInfNorm y)
  have hi : (y i).natAbs = siteInfNorm y := Fin.find_spec (exists_natAbs_eq_siteInfNorm y)
  have hbn : backwardNeighbor d y = y + Pi.single i (if 0 ≤ y i then 1 else -1) := rfl
  rw [hbn, mem_latticeBoxBoundary_iff]
  refine ⟨i, ?_, fun j hji ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.single_eq_same]; split_ifs <;> omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact natAbs_le_siteInfNorm y j

/-- `backwardNeighbor` increases the `ℓ^∞` norm by exactly `1`. -/
@[simp, grind =] theorem siteInfNorm_backwardNeighbor (d : ℕ) [NeZero d] (y : Fin d → ℤ) :
    siteInfNorm (backwardNeighbor d y) = siteInfNorm y + 1 :=
  siteInfNorm_of_mem_latticeBoxBoundary (backwardNeighbor_mem_latticeBoxBoundary_self y)

/-- If `y ∈ latticeCycle d N 0`, then `backwardNeighbor d y ∈ latticeBoxBoundary d N`. -/
theorem backwardNeighbor_mem_latticeBoxBoundary {d N : ℕ} [NeZero d] {y : Fin d → ℤ}
    (hy : y ∈ latticeCycle d N 0) : backwardNeighbor d y ∈ latticeBoxBoundary d N := by
  have hnorm : siteInfNorm y = N := by simpa using mem_latticeCycle_iff.mp hy
  exact hnorm ▸ backwardNeighbor_mem_latticeBoxBoundary_self y

/-- On the outermost shell `C_0`, `latticeBoxInteriorNeighbor d N` is a left inverse to
`backwardNeighbor d`. -/
theorem latticeBoxInteriorNeighbor_backwardNeighbor {d N : ℕ} [NeZero d] {y : Fin d → ℤ}
    (hy : y ∈ latticeCycle d N 0) : latticeBoxInteriorNeighbor d N (backwardNeighbor d y) = y := by
  have hbdry := backwardNeighbor_mem_latticeBoxBoundary hy
  have hybox : y ∈ latticeBox d N :=
    mem_latticeBox_iff.mpr (by have := mem_latticeCycle_iff.mp hy; omega)
  exact (eq_latticeBoxInteriorNeighbor_of_mem_latticeBox hbdry hybox
    (backwardNeighbor_mem_latticeNeighbors d y)).symm

/-- Unique inner neighbor lemma: if `w` is a nearest neighbor of `backwardNeighbor d y` with
`siteInfNorm w ≤ siteInfNorm y`, then `w = y`. -/
theorem eq_of_mem_latticeNeighbors_backwardNeighbor_of_siteInfNorm_le {d : ℕ} [NeZero d]
    {y w : Fin d → ℤ} (hw : w ∈ latticeNeighbors d (backwardNeighbor d y))
    (hnorm : siteInfNorm w ≤ siteInfNorm y) : w = y := by
  have hbdry := backwardNeighbor_mem_latticeBoxBoundary_self y
  exact (eq_latticeBoxInteriorNeighbor_of_mem_latticeBox hbdry
    (mem_latticeBox_iff.mpr hnorm) (latticeNeighbors_symm.mp hw)).trans
    (eq_latticeBoxInteriorNeighbor_of_mem_latticeBox hbdry
      (mem_latticeBox_iff.mpr le_rfl) (backwardNeighbor_mem_latticeNeighbors d y)).symm

/-- The outward backward neighbor map `backwardNeighbor d` is globally injective on `Fin d → ℤ`. -/
theorem backwardNeighbor_injective (d : ℕ) [NeZero d] :
    Function.Injective (backwardNeighbor d) := by
  intro y₁ y₂ h
  have hnorm : siteInfNorm y₁ = siteInfNorm y₂ := by
    have h1 := congrArg siteInfNorm h; simp only [siteInfNorm_backwardNeighbor] at h1; omega
  exact eq_of_mem_latticeNeighbors_backwardNeighbor_of_siteInfNorm_le
    (h ▸ mem_latticeNeighbors_backwardNeighbor d y₁) hnorm.le

/-- For `1 ≤ n ≤ N`, `backwardNeighbor d` maps `C_n` into the preceding shell `C_{n-1}`. -/
theorem backwardNeighbor_mem_latticeCycle_pred {d N n : ℕ} [NeZero d] {y : Fin d → ℤ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hy : y ∈ latticeCycle d N n) :
    backwardNeighbor d y ∈ latticeCycle d N (n - 1) := by
  rw [mem_latticeCycle_iff] at hy ⊢; rw [siteInfNorm_backwardNeighbor, hy]; omega

end BackwardNeighbor

/-! ### 6. Planar Equivalence, Entropy Arithmetic Bounds, and Concrete Witnesses -/

section EntropyAndEquiv

/-- Explicit equivalence between `ℤ × ℤ` and `Fin 2 → ℤ`. -/
def z2EquivFin2 : (ℤ × ℤ) ≃ (Fin 2 → ℤ) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- Evaluation of `z2EquivFin2`. -/
@[simp] theorem z2EquivFin2_apply (p : ℤ × ℤ) : z2EquivFin2 p = ![p.1, p.2] := (rfl)

/-- Evaluation of `z2EquivFin2.symm`. -/
@[simp] theorem z2EquivFin2_symm_apply (f : Fin 2 → ℤ) : z2EquivFin2.symm f = (f 0, f 1) := (rfl)

/-- Helper: `m ^ d + 1 ≤ (m + 1) ^ d` for `m ≥ 0` and `d ≥ 1`. -/
private lemma pow_add_one_le_add_one_pow {m : ℝ} (hm : 0 ≤ m) :
    ∀ {d : ℕ}, 1 ≤ d → m ^ d + 1 ≤ (m + 1) ^ d
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_one_le_add_one_pow hm (d := k + 1) (by omega)
    have h1 : 0 ≤ m ^ (k + 1) := pow_nonneg hm (k + 1)
    calc m ^ (k + 2) + 1 ≤ (m ^ (k + 1) + 1) * (m + 1) := by rw [pow_succ]; nlinarith
      _ ≤ (m + 1) ^ (k + 1) * (m + 1) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (m + 1) ^ (k + 2) := (pow_succ (m + 1) (k + 1)).symm

/-- Dimensional entropy arithmetic bound comparing `(4d)^|B_N| * (|B_N| + 1)^|∂B_N|` against
`exp ((log (4d) + 2 d^2) * |B_N|)` for all `d ≥ 1` and `N : ℕ`. -/
theorem latticeBox_entropy_arith (d N : ℕ) [NeZero d] :
    ((4 * d : ℝ) ^ (latticeBox d N).card) *
      (((latticeBox d N).card + 1 : ℝ) ^ (latticeBoxBoundary d N).card) ≤
      Real.exp ((Real.log (4 * d) + 2 * (d : ℝ) ^ 2) * ((latticeBox d N).card : ℝ)) := by
  have hd_pos : 0 < d := NeZero.pos d
  set V : ℕ := (latticeBox d N).card; set S : ℕ := (latticeBoxBoundary d N).card
  set m : ℝ := (2 * (N : ℝ) + 1)
  have hV_eq : (V : ℝ) = m ^ d := by simp [V, m]
  have hS_eq : (S : ℝ) = 2 * (d : ℝ) * m ^ (d - 1) := by simp [S, m]
  have hfactor1 : ((4 * d : ℝ) ^ V) = Real.exp ((V : ℝ) * Real.log (4 * (d : ℝ))) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
  have hbase : (V : ℝ) + 1 ≤ Real.exp ((d : ℝ) * m) :=
    calc (V : ℝ) + 1 = m ^ d + 1 := by rw [hV_eq]
      _ ≤ (m + 1) ^ d := pow_add_one_le_add_one_pow (by positivity) hd_pos
      _ ≤ (Real.exp m) ^ d := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp m) d
      _ = Real.exp ((d : ℝ) * m) := (Real.exp_natCast_mul d m).symm
  have hfactor2 : ((V : ℝ) + 1) ^ S ≤ Real.exp (2 * (d : ℝ) ^ 2 * (V : ℝ)) := by
    have hm_pow : m ^ (d - 1) * m = m ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    have hexp_eq : (S : ℝ) * ((d : ℝ) * m) = 2 * (d : ℝ) ^ 2 * (V : ℝ) := by
      rw [hS_eq, hV_eq, show 2 * (d : ℝ) * m ^ (d - 1) * ((d : ℝ) * m) =
        2 * (d : ℝ) ^ 2 * (m ^ (d - 1) * m) by ring, hm_pow]
    exact (pow_le_pow_left₀ (by positivity) hbase S).trans_eq
      ((Real.exp_natCast_mul S _).symm.trans (by rw [hexp_eq]))
  calc ((4 * d : ℝ) ^ V) * (((V : ℝ) + 1) ^ S)
      ≤ ((4 * d : ℝ) ^ V) * Real.exp (2 * (d : ℝ) ^ 2 * (V : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor2 (by positivity)
    _ = Real.exp ((Real.log (4 * (d : ℝ)) + 2 * (d : ℝ) ^ 2) * (V : ℝ)) := by
        rw [hfactor1, ← Real.exp_add]; congr 1; ring

/-- Explicit numerical bound `log 8 + 8 ≤ 11` for the `d = 2` entropy constant. -/
theorem latticeBox_entropy_const_two_le : Real.log (4 * (2 : ℝ)) + 2 * (2 : ℝ) ^ 2 ≤ 11 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 :=
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by positivity) hexp1 3
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog : Real.log (4 * (2 : ℝ)) ≤ 3 := by
    rw [show (4 * (2 : ℝ)) = 8 by norm_num, Real.log_le_iff_le_exp (by norm_num)]; exact hexp3
  linarith

/-! ### Concrete Witnesses (`d = 2`, `N = 0, 1`) -/

/-- Exact box and boundary cardinalities at `d = 2`, `N = 0, 1`. -/
theorem latticeBox_two_witness :
    (latticeBox 2 0).card = 1 ∧ (latticeBoxBoundary 2 0).card = 4 ∧
    (latticeBox 2 1).card = 9 ∧ (latticeBoxBoundary 2 1).card = 12 := by simp

/-- Positive and negative boundary membership witnesses at `d = 2`, `N = 0, 1`. -/
theorem latticeBoxBoundary_two_mem_witness :
    (![(1 : ℤ), 0] ∈ latticeBoxBoundary 2 0) ∧ (![(0 : ℤ), 0] ∉ latticeBoxBoundary 2 0) ∧
    (![(2 : ℤ), 1] ∈ latticeBoxBoundary 2 1) ∧ (![(2 : ℤ), 2] ∉ latticeBoxBoundary 2 1) := by
  refine ⟨mem_latticeBoxBoundary_iff.mpr ⟨0, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩,
    fun h ↦ by have := siteInfNorm_of_mem_latticeBoxBoundary h
               have h0 : siteInfNorm ![(0 : ℤ), 0] = 0 := by decide
               omega,
    mem_latticeBoxBoundary_iff.mpr ⟨0, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩, ?_⟩
  rw [mem_latticeBoxBoundary_iff]; rintro ⟨i, _, hj⟩
  fin_cases i
  · exact absurd (hj 1 (by decide)) (by decide)
  · exact absurd (hj 0 (by decide)) (by decide)

/-- Concrete evaluation witnesses for `latticeBoxInteriorNeighbor` and `backwardNeighbor`. -/
theorem backwardNeighbor_two_witness :
    latticeBoxInteriorNeighbor 2 0 ![1, 0] = 0 ∧
    latticeBoxInteriorNeighbor 2 1 ![2, 1] = ![1, 1] ∧
    backwardNeighbor 2 (0 : Fin 2 → ℤ) = ![1, 0] ∧
    backwardNeighbor 2 ![(-1 : ℤ), 1] = ![-2, 1] ∧
    backwardNeighbor 2 ![0, 1] = ![0, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [latticeBoxInteriorNeighbor_eq_of_coord (i := 0) (by decide)
      (fun j hj ↦ by fin_cases j <;> simp_all)]; ext i; fin_cases i <;> decide
  · rw [latticeBoxInteriorNeighbor_eq_of_coord (i := 0) (by decide)
      (fun j hj ↦ by fin_cases j <;> simp_all)]; ext i; fin_cases i <;> decide
  · rw [backwardNeighbor_zero]; ext i; fin_cases i <;> decide
  · have hn : siteInfNorm ![(-1 : ℤ), 1] = 1 := by decide
    rw [backwardNeighbor_eq_of_coord (i := 0) (by rw [hn]; decide)
      (fun j hj ↦ absurd hj (Fin.not_lt_zero j))]; ext i; fin_cases i <;> decide
  · have hn : siteInfNorm ![(0 : ℤ), 1] = 1 := by decide
    rw [backwardNeighbor_eq_of_coord (i := 1) (by rw [hn]; decide)
      (fun j hj ↦ by fin_cases j <;> simp_all)]; ext i; fin_cases i <;> decide

end EntropyAndEquiv

end ProbabilityTheory
