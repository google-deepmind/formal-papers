module

public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.MetricGirth

/-!
# Associated Digraph, Slice Sums, and Diagonal Similarity for Hypermatrices

Layer 3 digraph and scaling infrastructure for order-`r` hypermatrices (`Hypermatrix r V R`)
built on `PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius` and
`PaperLib.Combinatorics.Digraph`:

1. **Associated digraph (`Hypermatrix.digraph`)**:
   the directed graph `G_𝒜` on `V` with an arc `i → j` whenever some nonzero entry `A m ≠ 0`
   has head `m 0 = i` and some tail coordinate `m k = j` (`1 ≤ k`), together with symmetry,
   nonzero scalar-multiple invariance, completeness of `perturbAllOnes`, equivalence between
   strong connectivity of `A.digraph` and Friedland–Gaubert–Han weak irreducibility for
   nonnegative hypermatrices of order `2 ≤ r`, nonzero entry existence, out-neighbor nonemptiness,
   and finite directed distance/digirth bounds.
2. **Slice sums (`Hypermatrix.sliceSum`)**:
   the `i`-th slice sum `K_i(𝒜) = contract A 1 i`, additivity, scalar homogeneity,
   nonnegativity, strict positivity from a nonempty out-neighborhood in `A.digraph`, and
   upper/lower slice-sum contraction bounds over out-neighbors of `i`.
3. **Shao's diagonal similarity (`Hypermatrix.diagSim`)**:
   the diagonal similarity transform `D^{-(r-1)} 𝒜 D` for `d : V → R`, its identity and
   composition laws, preservation of entrywise nonnegativity, associated digraph, weak
   irreducibility, contraction scaling, Qi–Lim eigenpairs and eigenvalues, complexification,
   complex spectral radius, and slice-sum transformation
   `K_i(D^{-(r-1)} 𝒜 D) = (𝒜 d)_i / d_i^{r-1}`.
4. **Non-vacuity witnesses on `Fin 2` and `Fin 3`**:
   explicit calculations for `allDistinctTensor 2`, `unitTensor 2 (Fin 2)`, and a non-symmetric
   order-`3` cyclic weakly irreducible nonnegative tensor `cyclicFinThree` on `Fin 3` with
   digraph girth `3` and explicit diagonal-similarity invariants.

## Main declarations

* `Hypermatrix.digraph`, `Hypermatrix.digraph_def`, `Hypermatrix.digraph_adj`,
  `Hypermatrix.digraph_adj_iff_pos`, `Hypermatrix.isSymmetric_digraph_of_isSymmetric`,
  `Hypermatrix.digraph_smul_of_ne_zero`, `Hypermatrix.digraph_perturbAllOnes`,
  `Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible`,
  `Hypermatrix.IsWeaklyIrreducible.ne_zero`,
  `Hypermatrix.IsWeaklyIrreducible.outNeighborSet_digraph_nonempty`,
  `Hypermatrix.IsWeaklyIrreducible.edist_digraph_ne_top`,
  `Hypermatrix.IsWeaklyIrreducible.egirth_digraph_ne_top`.
* `Hypermatrix.sliceSum`, `Hypermatrix.sliceSum_def`, `Hypermatrix.sliceSum_apply`,
  `Hypermatrix.sliceSum_apply_succ`, `Hypermatrix.sliceSum_add`, `Hypermatrix.sliceSum_smul`,
  `Hypermatrix.sliceSum_nonneg`, `Hypermatrix.sliceSum_pos_of_outNeighborSet_digraph_nonempty`,
  `Hypermatrix.contract_le_sliceSum_mul_pow`, `Hypermatrix.sliceSum_mul_pow_le_contract`.
* `Hypermatrix.diagSim`, `Hypermatrix.diagSim_def`, `Hypermatrix.diagSim_apply_of_pos`,
  `Hypermatrix.diagSim_apply_succ`, `Hypermatrix.diagSim_one`, `Hypermatrix.diagSim_diagSim`,
  `Hypermatrix.isNonneg_diagSim`, `Hypermatrix.digraph_diagSim`,
  `Hypermatrix.isWeaklyIrreducible_diagSim_iff`, `Hypermatrix.contract_diagSim_apply`,
  `Hypermatrix.isEigenvector_diagSim_iff`, `Hypermatrix.isEigenvalue_diagSim_iff`,
  `Hypermatrix.toComplex_diagSim`, `Hypermatrix.spectralRadius_diagSim`,
  `Hypermatrix.sliceSum_diagSim`.
* `Hypermatrix.cyclicFinThree`, `Hypermatrix.not_isSymmetric_cyclicFinThree`,
  `Hypermatrix.isWeaklyIrreducible_cyclicFinThree`,
  `Hypermatrix.egirth_digraph_cyclicFinThree`,
  `Hypermatrix.not_isStronglyConnected_digraph_unitTensor_fin_two`.

## References

* Lizhu Sun, Baodong Zheng, Yimin Wei, Changjiang Bu, *Characterizations of the spectral radius
  of nonnegative weakly irreducible tensors via digraph*, arXiv:1507.07460 (2015) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Hypermatrix

private lemma prod_le_prod_of_nonneg_ring {ι R : Type*} {s : Finset ι} {f g : ι → R}
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-! ### Section 1: Associated digraph and equivalence with weak irreducibility -/

section DigraphBasic
variable {r : ℕ} {V R : Type*}

/-- The directed graph `G_𝒜` associated to an order-`r` hypermatrix `A : Hypermatrix r V R`:
there is a directed arc `i → j` if and only if some nonzero entry `A m ≠ 0` has head `m 0 = i`
and some tail coordinate `m k = j` with `1 ≤ k`. -/
def digraph [Zero R] (A : Hypermatrix r V R) : Digraph V where
  Adj i j := ∃ m : Fin r → V, A m ≠ 0 ∧ (∃ h : 0 < r, m ⟨0, h⟩ = i) ∧
    ∃ k : Fin r, 1 ≤ k.val ∧ m k = j

theorem digraph_def [Zero R] (A : Hypermatrix r V R) :
    A.digraph = ⟨fun i j ↦ ∃ m : Fin r → V, A m ≠ 0 ∧ (∃ h : 0 < r, m ⟨0, h⟩ = i) ∧
      ∃ k : Fin r, 1 ≤ k.val ∧ m k = j⟩ := rfl

@[simp, grind =] theorem digraph_adj [Zero R] (A : Hypermatrix r V R) (i j : V) :
    A.digraph.Adj i j ↔ ∃ m : Fin r → V, A m ≠ 0 ∧ (∃ h : 0 < r, m ⟨0, h⟩ = i) ∧
      ∃ k : Fin r, 1 ≤ k.val ∧ m k = j := Iff.rfl

/-- For an entrywise nonnegative hypermatrix over a partial order, adjacency in `A.digraph` is
witnessed by a strictly positive entry `0 < A m`. -/
theorem digraph_adj_iff_pos [Zero R] [PartialOrder R] {A : Hypermatrix r V R} (hA : A.IsNonneg)
    (i j : V) :
    A.digraph.Adj i j ↔ ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ = i) ∧
      ∃ k : Fin r, 1 ≤ k.val ∧ m k = j := by
  simp only [digraph_adj]
  refine exists_congr fun m ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun hm ↦ lt_of_le_of_ne (hA m) hm.symm, fun hm ↦ hm.ne'⟩

/-- The associated digraph of a symmetric hypermatrix is symmetric. -/
theorem isSymmetric_digraph_of_isSymmetric [Zero R] {A : Hypermatrix r V R}
    (hA : A.IsSymmetric) : A.digraph.IsSymmetric := by
  intro i j hij
  obtain ⟨m, hm, ⟨h0, hm0⟩, ⟨k, hk1, hmk⟩⟩ := (digraph_adj A i j).mp hij
  let σ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, h0⟩ k
  refine (digraph_adj A j i).mpr ⟨m ∘ σ, ?_, ⟨h0, ?_⟩, ⟨k, hk1, ?_⟩⟩
  · simpa [hA σ m] using hm
  · simp [σ, hmk]
  · simp [σ, hm0]

/-- Scaling a hypermatrix by a nonzero scalar preserves its associated digraph. -/
theorem digraph_smul_of_ne_zero {S : Type*} [Zero S] [Zero R] [SMulWithZero S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Hypermatrix r V R) :
    (c • A).digraph = A.digraph := by
  ext i j
  simp only [digraph_adj, Pi.smul_apply]
  refine exists_congr fun m ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h hm0 ↦ h (by simp [hm0]),
    fun h hm0 ↦ h ((eq_zero_or_eq_zero_of_smul_eq_zero hm0).resolve_left hc)⟩

/-- Adding any positive all-ones perturbation to a nonnegative hypermatrix of order `2 ≤ r` yields
the complete digraph `⊤`. -/
theorem digraph_perturbAllOnes [Semiring R] [PartialOrder R] [AddLeftStrictMono R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg) {ε : R} (hε : 0 < ε) :
    (perturbAllOnes A ε).digraph = ⊤ := by
  classical
  ext i j
  simp only [digraph_adj, Digraph.top_adj, iff_true]
  let m : Fin r → V := fun t ↦ if t.val = 0 then i else j
  refine ⟨m, (perturbAllOnes_pos hA hε m).ne', ⟨by omega, ?_⟩, ⟨⟨1, by omega⟩, by simp, ?_⟩⟩
  · simp [m]
  · simp [m]

/-- **Graph-theoretic characterization of weak irreducibility**: for a nonnegative order-`r`
(`2 ≤ r`) hypermatrix `A`, `A.digraph` is strongly connected if and only if `A` is weakly
irreducible. -/
theorem isStronglyConnected_digraph_iff_isWeaklyIrreducible [Zero R] [PartialOrder R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg) :
    A.digraph.IsStronglyConnected ↔ A.IsWeaklyIrreducible := by
  have hr0 : 0 < r := by omega
  rw [isWeaklyIrreducible_iff_of_pos hr0]
  constructor
  · intro hSC I hne huniv
    obtain ⟨u, hu, v, hv, hadj⟩ := hSC.exists_adj_mem_notMem hne huniv
    obtain ⟨m, hm_pos, ⟨h0, hm0⟩, ⟨k, _, hmk⟩⟩ := (digraph_adj_iff_pos hA u v).mp hadj
    have hm0' : m ⟨0, hr0⟩ = u := by simpa using hm0
    exact ⟨m, hm_pos, hm0'.symm ▸ hu, ⟨k, hmk.symm ▸ hv⟩⟩
  · intro hIrr u v
    let I : Set V := { w : V | Relation.ReflTransGen A.digraph.Adj u w }
    suffices hI : I = Set.univ by
      have hv : v ∈ I := hI ▸ Set.mem_univ v
      exact hv
    by_contra huniv
    obtain ⟨m, hm_pos, hm0, ⟨k, hmk⟩⟩ := hIrr I ⟨u, Relation.ReflTransGen.refl⟩ huniv
    have hk_ne0 : k ≠ ⟨0, hr0⟩ := fun h ↦ hmk (h ▸ hm0)
    have hk1 : 1 ≤ k.val := by
      have hne : k.val ≠ 0 := fun h ↦ hk_ne0 (Fin.ext h)
      omega
    have hadj : A.digraph.Adj (m ⟨0, hr0⟩) (m k) :=
      (digraph_adj_iff_pos hA _ _).mpr ⟨m, hm_pos, ⟨hr0, rfl⟩, ⟨k, hk1, rfl⟩⟩
    exact hmk (Relation.ReflTransGen.tail hm0 hadj)

/-- Every weakly irreducible hypermatrix of order `2 ≤ r` on a nontrivial index set is nonzero. -/
theorem IsWeaklyIrreducible.ne_zero [Nontrivial V] [Zero R] [PartialOrder R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hIrr : A.IsWeaklyIrreducible) : A ≠ 0 := by
  intro hA0
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have huniv : ({v₀} : Set V) ≠ Set.univ := fun h ↦
    hne (h ▸ Set.mem_univ v₁ : v₁ ∈ ({v₀} : Set V)).symm
  obtain ⟨m, hm_pos, -, -⟩ :=
    (isWeaklyIrreducible_iff_of_pos (by omega : 0 < r) A).mp hIrr {v₀} ⟨v₀, rfl⟩ huniv
  have hm0 : A m = 0 := congrFun hA0 m
  exact hm_pos.ne' hm0

/-- In a nonnegative weakly irreducible hypermatrix of order `2 ≤ r`, every vertex has a nonempty
out-neighborhood in `A.digraph` provided either `Nontrivial V` or `A ≠ 0`. -/
theorem IsWeaklyIrreducible.outNeighborSet_digraph_nonempty [Zero R] [PartialOrder R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    (hne : Nontrivial V ∨ A ≠ 0) (v : V) : (A.digraph.outNeighborSet v).Nonempty := by
  by_cases hsub : Subsingleton V
  · have hA_ne : A ≠ 0 :=
      hne.elim (fun hnt ↦ absurd hsub (not_subsingleton_iff_nontrivial.mpr hnt)) id
    have hex : ∃ m : Fin r → V, A m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA_ne (funext hall)
    obtain ⟨m, hm⟩ := hex
    refine ⟨v, (digraph_adj A v v).mpr ⟨m, hm, ⟨by omega, Subsingleton.elim _ _⟩,
      ⟨⟨1, by omega⟩, by simp, Subsingleton.elim _ _⟩⟩⟩
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hw⟩ := @exists_ne V hnt v
    have hreach := (isStronglyConnected_digraph_iff_isWeaklyIrreducible hr hA).mpr hIrr v w
    rcases Relation.ReflTransGen.cases_head hreach with hvw | ⟨y, hvy, _⟩
    · exact (hw hvw.symm).elim
    · exact ⟨y, hvy⟩

/-- Every pair of vertices in the associated digraph of a nonnegative weakly irreducible
hypermatrix (`2 ≤ r`) has finite extended directed distance. -/
theorem IsWeaklyIrreducible.edist_digraph_ne_top [Zero R] [PartialOrder R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    (u v : V) : A.digraph.edist u v ≠ ⊤ :=
  Digraph.edist_ne_top_iff_reflTransGen.mpr
    ((isStronglyConnected_digraph_iff_isWeaklyIrreducible hr hA).mpr hIrr u v)

/-- On a nontrivial vertex type, the associated digraph of a nonnegative weakly irreducible
hypermatrix (`2 ≤ r`) has finite extended digirth. -/
theorem IsWeaklyIrreducible.egirth_digraph_ne_top [Nontrivial V] [Zero R] [PartialOrder R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    A.digraph.egirth ≠ ⊤ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hSC := (isStronglyConnected_digraph_iff_isWeaklyIrreducible hr hA).mpr hIrr
  have hreach := hSC u v
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨y, huy, _⟩
  · exact (huv rfl).elim
  · have hed : A.digraph.edist y u ≠ ⊤ :=
      Digraph.edist_ne_top_iff_reflTransGen.mpr (hSC y u)
    have hle : A.digraph.egirth ≤ 1 + A.digraph.edist y u :=
      Digraph.egirth_le_one_add_edist_of_adj huy
    exact ne_top_of_le_ne_top (by simp [hed]) hle

end DigraphBasic

/-! ### Section 2: Slice sums and out-neighbor contraction bounds -/

section SliceSums
variable {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]

/-- The `i`-th slice sum `K_i(𝒜) = (𝒜 1)_i` of an order-`r` hypermatrix `A`. -/
def sliceSum (A : Hypermatrix r V R) (i : V) : R := contract A 1 i

theorem sliceSum_def (A : Hypermatrix r V R) : A.sliceSum = contract A 1 := rfl

@[simp, grind =] theorem sliceSum_apply (A : Hypermatrix r V R) (i : V) :
    A.sliceSum i = contract A 1 i := rfl

/-- The `0`-order slice sum vanishes identically. -/
theorem sliceSum_zero_order (A : Hypermatrix 0 V R) (i : V) : A.sliceSum i = 0 := by
  simp [sliceSum_apply]

/-- Explicit slice-sum formula for order `r + 1`: `K_i(𝒜) = ∑ m : Fin r → V, A (Fin.cons i m)`. -/
theorem sliceSum_apply_succ (A : Hypermatrix (r + 1) V R) (i : V) :
    A.sliceSum i = ∑ m : Fin r → V, A (Fin.cons i m) := by
  simp [sliceSum_apply, contract_apply_succ]

/-- Slice sums are additive in the hypermatrix argument. -/
theorem sliceSum_add (A B : Hypermatrix r V R) :
    (A + B).sliceSum = A.sliceSum + B.sliceSum :=
  contract_add A B 1

/-- Slice sums are linear with respect to left scalar multiplication of the hypermatrix. -/
theorem sliceSum_smul (c : R) (A : Hypermatrix r V R) :
    (c • A).sliceSum = c • A.sliceSum :=
  contract_smul_left c A 1

section Ordered
variable [PartialOrder R] [IsOrderedRing R]

/-- Every slice sum of an entrywise nonnegative hypermatrix is nonnegative. -/
theorem sliceSum_nonneg {A : Hypermatrix r V R} (hA : A.IsNonneg) (i : V) : 0 ≤ A.sliceSum i :=
  contract_nonneg hA (fun _ ↦ zero_le_one) i

/-- If `1 ≤ r`, `A` is nonnegative, and `i` has a nonempty out-neighborhood in `A.digraph`, then
the `i`-th slice sum `A.sliceSum i` is strictly positive. -/
theorem sliceSum_pos_of_outNeighborSet_digraph_nonempty (hr : 1 ≤ r) {A : Hypermatrix r V R}
    (hA : A.IsNonneg) {i : V} (hne : (A.digraph.outNeighborSet i).Nonempty) :
    0 < A.sliceSum i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨j, hj⟩ := hne
  rw [Digraph.mem_outNeighborSet_iff, digraph_adj_iff_pos hA] at hj
  obtain ⟨m, hm_pos, ⟨h0, hm0⟩, _⟩ := hj
  have hm0' : m 0 = i := hm0
  have hcons : Fin.cons i (Fin.tail m) = m := hm0' ▸ Fin.cons_self_tail m
  have hsingle : A (Fin.cons i (Fin.tail m)) ≤ ∑ t : Fin k → V, A (Fin.cons i t) :=
    Finset.single_le_sum (fun t _ ↦ hA (Fin.cons i t)) (Finset.mem_univ (Fin.tail m))
  rw [sliceSum_apply_succ]
  exact lt_of_lt_of_le (hcons.symm ▸ hm_pos) hsingle

/-- Upper slice-sum contraction bound: if `1 ≤ r`, `A` is nonnegative, `0 ≤ x`, and `x w ≤ M`
for every out-neighbor `w` of `i` in `A.digraph`, then
`contract A x i ≤ A.sliceSum i * M ^ (r - 1)`. -/
theorem contract_le_sliceSum_mul_pow (hr : 1 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg)
    {x : V → R} (hx : ∀ j : V, 0 ≤ x j) {i : V} {M : R}
    (hM : ∀ w ∈ A.digraph.outNeighborSet i, x w ≤ M) :
    contract A x i ≤ A.sliceSum i * M ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, contract_apply_succ, sliceSum_apply_succ, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases ht0 : A (Fin.cons i t) = 0
  · simp [ht0]
  · have hmem : ∀ j : Fin k, t j ∈ A.digraph.outNeighborSet i := fun j ↦ by
      rw [Digraph.mem_outNeighborSet_iff, digraph_adj]
      exact ⟨Fin.cons i t, ht0, ⟨Nat.succ_pos k, rfl⟩,
        ⟨j.succ, Nat.succ_le_succ (Nat.zero_le _), rfl⟩⟩
    refine mul_le_mul_of_nonneg_left ?_ (hA _)
    calc (∏ j : Fin k, x (t j)) ≤ ∏ _j : Fin k, M :=
          prod_le_prod_of_nonneg_ring (fun j _ ↦ hx (t j)) fun j _ ↦ hM (t j) (hmem j)
      _ = M ^ k := by simp

/-- Lower slice-sum contraction bound: if `1 ≤ r`, `A` is nonnegative, `0 ≤ m`, and `m ≤ x w`
for every out-neighbor `w` of `i` in `A.digraph`, then
`A.sliceSum i * m ^ (r - 1) ≤ contract A x i`. -/
theorem sliceSum_mul_pow_le_contract (hr : 1 ≤ r) {A : Hypermatrix r V R} (hA : A.IsNonneg)
    {x : V → R} {i : V} {m : R} (hm0 : 0 ≤ m)
    (hm : ∀ w ∈ A.digraph.outNeighborSet i, m ≤ x w) :
    A.sliceSum i * m ^ (r - 1) ≤ contract A x i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, contract_apply_succ, sliceSum_apply_succ, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases ht0 : A (Fin.cons i t) = 0
  · simp [ht0]
  · have hmem : ∀ j : Fin k, t j ∈ A.digraph.outNeighborSet i := fun j ↦ by
      rw [Digraph.mem_outNeighborSet_iff, digraph_adj]
      exact ⟨Fin.cons i t, ht0, ⟨Nat.succ_pos k, rfl⟩,
        ⟨j.succ, Nat.succ_le_succ (Nat.zero_le _), rfl⟩⟩
    refine mul_le_mul_of_nonneg_left ?_ (hA _)
    calc m ^ k = ∏ _j : Fin k, m := by simp
      _ ≤ ∏ j : Fin k, x (t j) :=
          prod_le_prod_of_nonneg_ring (fun _ _ ↦ hm0) fun j _ ↦ hm (t j) (hmem j)

end Ordered

end SliceSums

/-! ### Section 3: Shao's diagonal similarity `diagSim` -/

section DiagSimBasic
variable {r : ℕ} {V R : Type*} [DivisionCommMonoid R]

/-- Shao's diagonal similarity `D^{-(r-1)} 𝒜 D` of an order-`r` hypermatrix `A` by `d : V → R`
(equal to `A` when `r = 0`). -/
def diagSim (d : V → R) (A : Hypermatrix r V R) : Hypermatrix r V R := fun m ↦
  if h : 0 < r then
    (d (m ⟨0, h⟩))⁻¹ ^ (r - 1) * A m * ∏ j : Fin (r - 1), d (m ⟨j.val + 1, by omega⟩)
  else A m

theorem diagSim_def (d : V → R) (A : Hypermatrix r V R) :
    diagSim d A = fun m ↦
      if h : 0 < r then
        (d (m ⟨0, h⟩))⁻¹ ^ (r - 1) * A m * ∏ j : Fin (r - 1), d (m ⟨j.val + 1, by omega⟩)
      else A m := rfl

@[simp, grind =] theorem diagSim_apply_of_pos (hr : 0 < r) (d : V → R) (A : Hypermatrix r V R)
    (m : Fin r → V) :
    diagSim d A m =
      (d (m ⟨0, hr⟩))⁻¹ ^ (r - 1) * A m * ∏ j : Fin (r - 1), d (m ⟨j.val + 1, by omega⟩) := by
  simp [diagSim_def, hr]

/-- Diagonal similarity on an order-`0` hypermatrix is the identity. -/
theorem diagSim_zero_order (d : V → R) (A : Hypermatrix 0 V R) :
    diagSim d A = A := by
  ext m; simp [diagSim_def]

/-- Entry formula for `diagSim` at successor order `r + 1`. -/
theorem diagSim_apply_succ (d : V → R) (A : Hypermatrix (r + 1) V R) (m : Fin (r + 1) → V) :
    diagSim d A m = (d (m 0))⁻¹ ^ r * A m * ∏ j : Fin r, d (m j.succ) := by
  rw [diagSim_apply_of_pos (Nat.succ_pos r)]
  rfl

/-- Entry formula for `diagSim` on a `Fin.cons i m` multi-index of order `r + 1`. -/
theorem diagSim_cons (d : V → R) (A : Hypermatrix (r + 1) V R) (i : V) (m : Fin r → V) :
    diagSim d A (Fin.cons i m) = (d i)⁻¹ ^ r * A (Fin.cons i m) * ∏ j : Fin r, d (m j) := by
  rw [diagSim_apply_succ]
  simp

/-- Diagonal similarity by the all-ones vector `1` is the identity transformation. -/
@[simp] theorem diagSim_one (A : Hypermatrix r V R) : diagSim (1 : V → R) A = A := by
  ext m
  by_cases hr : 0 < r
  · simp [hr]
  · simp [diagSim_def, hr]

end DiagSimBasic

section DiagSimField
variable {r : ℕ} {V R : Type*}

/-- Composition law for Shao's diagonal similarity over a field with everywhere nonzero diagonal
vectors `d₁` and `d₂`. -/
theorem diagSim_diagSim [Field R] {d₁ d₂ : V → R} (hd₁ : ∀ i : V, d₁ i ≠ 0)
    (hd₂ : ∀ i : V, d₂ i ≠ 0) (A : Hypermatrix r V R) :
    diagSim d₁ (diagSim d₂ A) = diagSim (fun i ↦ d₁ i * d₂ i) A := by
  ext m
  by_cases hr : 0 < r
  · simp only [diagSim_apply_of_pos hr]
    have h0₁ : d₁ (m ⟨0, hr⟩) ≠ 0 := hd₁ _
    have h0₂ : d₂ (m ⟨0, hr⟩) ≠ 0 := hd₂ _
    have hprod :
        (∏ j : Fin (r - 1), d₁ (m ⟨j.val + 1, by omega⟩) * d₂ (m ⟨j.val + 1, by omega⟩)) =
        (∏ j : Fin (r - 1), d₁ (m ⟨j.val + 1, by omega⟩)) *
          (∏ j : Fin (r - 1), d₂ (m ⟨j.val + 1, by omega⟩)) :=
      Finset.prod_mul_distrib
    rw [hprod, inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
      one_div_pow, one_div_pow, one_div_pow, mul_pow]
    field_simp
  · simp [diagSim_def, hr]

/-- Nonnegative diagonal similarity preserves entrywise nonnegativity. -/
theorem isNonneg_diagSim [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] {d : V → R}
    {A : Hypermatrix r V R} (hA : A.IsNonneg) (hd : ∀ i : V, 0 ≤ d i) :
    (diagSim d A).IsNonneg := fun m ↦ by
  by_cases hr : 0 < r
  · rw [diagSim_apply_of_pos hr]
    exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hd _)) _) (hA m))
      (Finset.prod_nonneg fun j _ ↦ hd _)
  · simp only [diagSim_def, hr, ↓reduceDIte]
    exact hA m

/-- Invertible diagonal similarity preserves the associated digraph `A.digraph`. -/
theorem digraph_diagSim [Field R] {d : V → R} (hd : ∀ i : V, d i ≠ 0)
    (A : Hypermatrix r V R) : (diagSim d A).digraph = A.digraph := by
  ext i j
  simp only [digraph_adj]
  refine exists_congr fun m ↦ and_congr_left fun ⟨⟨h0, _⟩, _⟩ ↦ ?_
  rw [diagSim_apply_of_pos h0]
  have h1 : (d (m ⟨0, h0⟩))⁻¹ ^ (r - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero (hd _))
  have h2 : (∏ k : Fin (r - 1), d (m ⟨k.val + 1, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd _
  exact ⟨fun h hm0 ↦ h (by simp [hm0]), fun h ↦ mul_ne_zero (mul_ne_zero h1 h) h2⟩

/-- Strictly positive diagonal similarity preserves and reflects weak irreducibility of a
nonnegative hypermatrix of order `2 ≤ r`. -/
theorem isWeaklyIrreducible_diagSim_iff [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hr : 2 ≤ r) {d : V → R} (hd : ∀ i : V, 0 < d i) {A : Hypermatrix r V R} (hA : A.IsNonneg) :
    (diagSim d A).IsWeaklyIrreducible ↔ A.IsWeaklyIrreducible := by
  rw [← isStronglyConnected_digraph_iff_isWeaklyIrreducible hr
    (isNonneg_diagSim hA fun i ↦ (hd i).le),
    digraph_diagSim (fun i ↦ (hd i).ne') A,
    isStronglyConnected_digraph_iff_isWeaklyIrreducible hr hA]

/-- Contraction of a diagonally similar hypermatrix:
`contract (diagSim d A) x i = (d i)⁻¹ ^ (r - 1) * contract A (fun j ↦ d j * x j) i`. -/
theorem contract_diagSim_apply [Fintype V] [Semifield R] (d : V → R) (A : Hypermatrix r V R)
    (x : V → R) (i : V) :
    contract (diagSim d A) x i = (d i)⁻¹ ^ (r - 1) * contract A (fun j ↦ d j * x j) i := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, contract_apply_succ, diagSim_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring

/-- Eigenvector correspondence under invertible diagonal similarity (`1 ≤ r`):
`x` is a `μ`-eigenvector of `diagSim d A` if and only if `fun j ↦ d j * x j` is a
`μ`-eigenvector of `A`. -/
theorem isEigenvector_diagSim_iff [Fintype V] [Field R] (hr : 1 ≤ r) {d : V → R}
    (hd : ∀ i : V, d i ≠ 0) (A : Hypermatrix r V R) (μ : R) (x : V → R) :
    (diagSim d A).IsEigenvector μ x ↔ A.IsEigenvector μ (fun j ↦ d j * x j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [isEigenvector_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hx h0
      exact hx (funext fun j ↦ (mul_eq_zero.mp (congrFun h0 j)).resolve_left (hd j))
    · intro hdx hx
      apply hdx
      ext j
      simp [hx]
  · constructor
    · intro heq
      ext i
      have hi := congrFun heq i
      simp only [Nat.add_sub_cancel, contract_diagSim_apply, Pi.smul_apply, smul_eq_mul,
        powVec_apply] at hi ⊢
      calc contract A (fun j ↦ d j * x j) i
          = d i ^ k * ((d i)⁻¹ ^ k * contract A (fun j ↦ d j * x j) i) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hd i), one_pow, one_mul]
        _ = d i ^ k * (μ * x i ^ k) := by rw [hi]
        _ = μ * (d i * x i) ^ k := by rw [mul_pow]; ring
    · intro heq
      ext i
      have hi := congrFun heq i
      simp only [Nat.add_sub_cancel, contract_diagSim_apply, Pi.smul_apply, smul_eq_mul,
        powVec_apply] at hi ⊢
      rw [hi, mul_pow]
      have hdk : (d i)⁻¹ ^ k * d i ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (hd i), one_pow]
      calc (d i)⁻¹ ^ k * (μ * (d i ^ k * x i ^ k))
          = μ * (((d i)⁻¹ ^ k * d i ^ k) * x i ^ k) := by ring
        _ = μ * x i ^ k := by rw [hdk, one_mul]

/-- Eigenvalue invariance under invertible diagonal similarity (`1 ≤ r`). -/
theorem isEigenvalue_diagSim_iff [Fintype V] [Field R] (hr : 1 ≤ r) {d : V → R}
    (hd : ∀ i : V, d i ≠ 0) (A : Hypermatrix r V R) (μ : R) :
    (diagSim d A).IsEigenvalue μ ↔ A.IsEigenvalue μ := by
  simp only [isEigenvalue_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun j ↦ d j * x j, (isEigenvector_diagSim_iff hr hd A μ x).mp hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun j ↦ (d j)⁻¹ * y j, (isEigenvector_diagSim_iff hr hd A μ _).mpr ?_⟩
    have hy' : (fun j ↦ d j * ((d j)⁻¹ * y j)) = y := funext fun j ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (hd j), one_mul]
    rwa [hy']

/-- Complexification commutes with Shao's diagonal similarity. -/
theorem toComplex_diagSim (d : V → ℝ) (A : Hypermatrix r V ℝ) :
    toComplex (diagSim d A) = diagSim (fun i ↦ (d i : ℂ)) (toComplex A) := by
  ext m
  by_cases hr : 0 < r
  · simp [toComplex_apply, hr]
  · simp [toComplex_apply, diagSim_def, hr]

/-- **Spectral radius invariance under diagonal similarity**: for `1 ≤ r` and everywhere nonzero
`d : V → ℝ`, `(diagSim d A).spectralRadius = A.spectralRadius`. -/
theorem spectralRadius_diagSim [Fintype V] (hr : 1 ≤ r) {d : V → ℝ} (hd : ∀ i : V, d i ≠ 0)
    (A : Hypermatrix r V ℝ) : (diagSim d A).spectralRadius = A.spectralRadius := by
  have hdC : ∀ i : V, (d i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hd i)
  simp only [spectralRadius_def, toComplex_diagSim]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun μ ↦ and_congr_left fun _ ↦
    isEigenvalue_diagSim_iff hr hdC (toComplex A) μ

/-- Slice-sum formula under invertible diagonal similarity (`1 ≤ r`):
`(diagSim d A).sliceSum i = contract A d i / d i ^ (r - 1)`. -/
theorem sliceSum_diagSim [Fintype V] [Field R] (hr : 1 ≤ r) {d : V → R} (hd : ∀ i : V, d i ≠ 0)
    (A : Hypermatrix r V R) (i : V) :
    (diagSim d A).sliceSum i = contract A d i / d i ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [sliceSum_apply, contract_diagSim_apply]
  have hmul : (fun j : V ↦ d j * (1 : V → R) j) = d := funext fun j ↦ mul_one (d j)
  rw [hmul, Nat.add_sub_cancel]
  exact eq_div_of_mul_eq (pow_ne_zero k (hd i)) (by
    rw [mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero k (hd i)), one_mul])

end DiagSimField

/-! ### Section 4: Concrete `[Nontrivial]` witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Non-symmetric order-`3` cyclic tensor on `Fin 3` with entry `1` at `(i, i + 1, i + 1)` and
`0` elsewhere. -/
def cyclicFinThree : Hypermatrix 3 (Fin 3) ℝ :=
  fun m ↦ if m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 then 1 else 0

theorem cyclicFinThree_def :
    cyclicFinThree = fun m : Fin 3 → Fin 3 ↦
      if m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem cyclicFinThree_apply (m : Fin 3 → Fin 3) :
    cyclicFinThree m = if m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 then 1 else 0 := rfl

/-- Entrywise nonnegativity of `cyclicFinThree`. -/
theorem isNonneg_cyclicFinThree : cyclicFinThree.IsNonneg := fun m ↦ by
  rw [cyclicFinThree_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- `cyclicFinThree` is not mode-symmetric. -/
theorem not_isSymmetric_cyclicFinThree : ¬ cyclicFinThree.IsSymmetric := by
  intro hsym
  have h01 := hsym (Equiv.swap 0 1) ![0, 1, 1]
  norm_num [cyclicFinThree_apply] at h01

/-- The associated digraph of `cyclicFinThree` is the directed `3`-cycle `u ↦ u + 1`. -/
theorem digraph_cyclicFinThree :
    cyclicFinThree.digraph = ⟨fun u v : Fin 3 ↦ v = u + 1⟩ := by
  ext u v
  simp only [digraph_adj, cyclicFinThree_apply]
  constructor
  · rintro ⟨m, hm, ⟨_, hm0⟩, ⟨k, hk1, hmk⟩⟩
    have hm' : m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 := by
      by_contra hnot
      simp [hnot] at hm
    have hm0' : m 0 = u := hm0
    fin_cases k
    · simp at hk1
    · exact hmk.symm.trans (hm'.1.trans (congrArg (· + 1) hm0'))
    · exact hmk.symm.trans (hm'.2.trans (congrArg (· + 1) hm0'))
  · intro huv
    refine ⟨![u, v, v], ?_, ⟨by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
    simp [huv]

/-- The associated digraph of `cyclicFinThree` is strongly connected. -/
theorem isStronglyConnected_digraph_cyclicFinThree :
    cyclicFinThree.digraph.IsStronglyConnected := by
  rw [digraph_cyclicFinThree]
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by decide : (1 : Fin 3) = 0 + 1))
      (Relation.ReflTransGen.single (by decide : (2 : Fin 3) = 1 + 1))
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by decide : (2 : Fin 3) = 1 + 1))
      (Relation.ReflTransGen.single (by decide : (0 : Fin 3) = 2 + 1))
  · exact .refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by decide : (0 : Fin 3) = 2 + 1))
      (Relation.ReflTransGen.single (by decide : (1 : Fin 3) = 0 + 1))
  · exact .refl

/-- `cyclicFinThree` is an explicit non-symmetric order-`3` weakly irreducible tensor on
`Fin 3`. -/
theorem isWeaklyIrreducible_cyclicFinThree : cyclicFinThree.IsWeaklyIrreducible :=
  (isStronglyConnected_digraph_iff_isWeaklyIrreducible (by decide)
    isNonneg_cyclicFinThree).mp isStronglyConnected_digraph_cyclicFinThree

/-- The associated digraph of `cyclicFinThree` is loopless and has extended digirth `3`. -/
theorem egirth_digraph_cyclicFinThree :
    cyclicFinThree.digraph.IsLoopless ∧ cyclicFinThree.digraph.egirth = 3 := by
  rw [digraph_cyclicFinThree]
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hloop : D.IsLoopless := fun v ↦ by fin_cases v <;> decide
  have h02 : D.edist 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · let p : TauCeti.ArrowWalk D.AdjHom 0 2 :=
        ((TauCeti.ArrowWalk.nil 0).cons ⟨(rfl : (1 : Fin 3) = 0 + 1)⟩).cons
          ⟨(rfl : (2 : Fin 3) = 1 + 1)⟩
      exact (Digraph.edist_le_length p).trans_eq rfl
    · by_contra hlt
      have hle1 : D.edist 0 2 ≤ 1 := Order.le_of_lt_add_one (lt_of_not_ge hlt)
      obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hle1
      cases p with
      | @cons x _ q e =>
        have hq : TauCeti.ArrowWalk.length q = 0 := by
          change TauCeti.ArrowWalk.length q + 1 ≤ 1 at hp
          omega
        have hx : (0 : Fin 3) = x := @Quiver.Path.eq_of_length_zero (Fin 3) ⟨D.AdjHom⟩ 0 x q hq
        exact absurd (hx ▸ e.down : D.Adj 0 2) (by decide)
  have heg : D.egirth = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := Digraph.egirth_le_one_add_edist_of_adj (D := D) (u := 2) (v := 0) rfl
      rwa [h02] at hle
    · rw [Digraph.le_egirth_iff]
      intro v c hc
      have h2 : 2 ≤ c.length := hloop.two_le_length_of_isCycle hc
      have hne2 : c.length ≠ 2 := by
        intro hlen
        cases c with
        | nil => simp at hlen
        | @cons x _ p e =>
          cases p with
          | nil => simp at hlen
          | @cons y _ q e' =>
            have hq : TauCeti.ArrowWalk.length q = 0 := by
              change TauCeti.ArrowWalk.length q + 1 + 1 = 2 at hlen
              omega
            have hvy : v = y := @Quiver.Path.eq_of_length_zero (Fin 3) ⟨D.AdjHom⟩ v y q hq
            have h1 : x = v + 1 := hvy ▸ e'.down
            have h2' : v = x + 1 := e.down
            rw [h1] at h2'
            fin_cases v <;> exact absurd h2' (by decide)
      exact_mod_cast show 3 ≤ c.length by omega
  exact ⟨hloop, heg⟩

/-- Every slice sum of `cyclicFinThree` equals `1`. -/
theorem sliceSum_cyclicFinThree (i : Fin 3) : cyclicFinThree.sliceSum i = 1 := by
  rw [sliceSum_apply_succ, Finset.sum_eq_single ![i + 1, i + 1]]
  · simp [cyclicFinThree_apply]
  · intro m _ hm
    have hnot : ¬ (m 0 = i + 1 ∧ m 1 = i + 1) := fun ⟨h0, h1⟩ ↦ hm (funext fun t ↦ by
      fin_cases t <;> simp [h0, h1])
    change (if m 0 = i + 1 ∧ m 1 = i + 1 then (1 : ℝ) else 0) = 0
    simp [hnot]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- Concrete diagonal-similarity slice-sum and weak-irreducibility witness on `Fin 3`. -/
theorem sliceSum_diagSim_cyclicFinThree :
    (diagSim ![(1 : ℝ), 2, 4] cyclicFinThree).sliceSum 0 = 4 ∧
      (diagSim ![(1 : ℝ), 2, 4] cyclicFinThree).IsWeaklyIrreducible := by
  have hd_pos : ∀ i : Fin 3, (0 : ℝ) < ![(1 : ℝ), 2, 4] i := fun i ↦ by fin_cases i <;> norm_num
  have hd_ne : ∀ i : Fin 3, ![(1 : ℝ), 2, 4] i ≠ 0 := fun i ↦ (hd_pos i).ne'
  refine ⟨?_, (isWeaklyIrreducible_diagSim_iff (by decide) hd_pos
    isNonneg_cyclicFinThree).mpr isWeaklyIrreducible_cyclicFinThree⟩
  rw [sliceSum_diagSim (by decide) hd_ne]
  rw [contract_apply_succ, Finset.sum_eq_single ![(1 : Fin 3), 1]]
  · norm_num [cyclicFinThree_apply]
  · intro m _ hm
    have hnot : ¬ (m 0 = 1 ∧ m 1 = 1) := fun ⟨h0, h1⟩ ↦ hm (funext fun t ↦ by
      fin_cases t <;> simp [h0, h1])
    change (if m 0 = 1 ∧ m 1 = 1 then (1 : ℝ) else 0) * _ = 0
    simp [hnot]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- Negative witness on `Fin 2`: the associated digraph of `unitTensor 2 (Fin 2)` is not
strongly connected. -/
theorem not_isStronglyConnected_digraph_unitTensor_fin_two :
    ¬ (unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ).digraph.IsStronglyConnected := by
  rw [isStronglyConnected_digraph_iff_isWeaklyIrreducible (by decide)
    (isNonneg_unitTensor 2 (Fin 2))]
  exact not_isWeaklyIrreducible_unitTensor_fin_two

/-- Concrete `Fin 2` witness verifying invariance of weak irreducibility and spectral radius
under `diagSim ![1, 2]` on `allDistinctTensor 2`, along with explicit shifted slice sums. -/
theorem diagSim_allDistinctTensor_fin_two_witness :
    let d : Fin 2 → ℝ := ![1, 2]
    let A : Hypermatrix 2 (Fin 2) ℝ := allDistinctTensor 2
    (diagSim d A).IsWeaklyIrreducible ∧
      (diagSim d A).spectralRadius = 1 ∧
      (diagSim d A).sliceSum 0 = 2 ∧
      (diagSim d A).sliceSum 1 = 1 / 2 := by
  intro d A
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_ne : ∀ i : Fin 2, d i ≠ 0 := fun i ↦ (hd_pos i).ne'
  have hIrr : A.IsWeaklyIrreducible := isWeaklyIrreducible_allDistinctTensor (by decide)
  refine ⟨(isWeaklyIrreducible_diagSim_iff (by decide) hd_pos
    (isNonneg_allDistinctTensor 2)).mpr hIrr, ?_, ?_, ?_⟩
  · rw [spectralRadius_diagSim (by decide) hd_ne]
    exact spectralRadius_allDistinctTensor_fin_two
  · rw [sliceSum_diagSim (by decide) hd_ne, contract_allDistinctTensor_apply (by decide)]
    have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [her0]
    norm_num [d]
  · rw [sliceSum_diagSim (by decide) hd_ne, contract_allDistinctTensor_apply (by decide)]
    have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [her1]
    norm_num [d]

end Witnesses

end Hypermatrix
