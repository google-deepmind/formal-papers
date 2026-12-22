module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Data.Nat.Popcount

/-!
# Binary Hypercube Enumeration, Coordinate Slices, and Subcube Characterizations

This module develops the binary representation bijection `Fin (2 ^ n) ≃ (Fin n → Bool)`, the
binomial Hamming weight `PaperLib.Nat.popcountChoose`, coordinate slices of the $n$-cube and their
induced $(n - 1)$-cube graph isomorphisms, and bit-pattern characterizations of $q$-dimensional
subcubes.

## Main definitions

* `PaperLib.Nat.binVec`, `PaperLib.Nat.ofBoolVec`, `PaperLib.Nat.finTwoPowEquivBoolVec`,
  `PaperLib.Nat.popcountChoose`: binary vector encoding, decoding, bijection
  `Fin (2 ^ n) ≃ (Fin n → Bool)`, and $h_q(i) = \binom{h(i)}{q}$.
* `PaperLib.Subcube.hypercubeSlice`, `PaperLib.Subcube.vertexSlice`,
  `PaperLib.Subcube.hypercubeSliceGraphIso`: coordinate slices and induced $(n - 1)$-cube graph
  isomorphism.
* `PaperLib.Subcube.dimOneEquivEdgeFinset`: canonical bijection between $1$-dimensional subcubes
  and hypercube edges.

## Main results

* `PaperLib.Nat.binVec_ofBoolVec`, `PaperLib.Nat.ofBoolVec_binVec`,
  `PaperLib.Nat.card_filter_binVec_eq_popcount`: binary vector round-trip identities and Hamming
  weight identification with `Nat.popcount`.
* `PaperLib.Nat.popcountChoose_two_pow_add`: Pascal-type recurrence across powers of two.
* `PaperLib.Subcube.exists_dim_eq_and_verts_eq_iff`: bit-pattern characterization of
  $q$-dimensional subcubes of `Fin n → Bool`.
* `PaperLib.Subcube.verts_eq_pair_of_dim_eq_one`: vertex pair characterization of $1$-subcubes.

## References

* L. H. Harper, *Optimal Assignments of Numbers to Vertices*, J. Soc. Indust. Appl. Math. 12(1),
  131–135 (1964), DOI: 10.1137/0112012.
* B. Bollobás and I. Leader, *Compressions and isoperimetric inequalities*, J. Combin. Theory
  Ser. A 56(1), 47–62 (1991), DOI: 10.1016/0097-3165(91)90021-8.
* S. Jukna, *Extremal Combinatorics*, Springer (2011), DOI: 10.1007/978-3-642-17364-6.
* Lewis Wright, Conor Mc Keever, Jeremy T. First, Rory Johnston, Jeremy Tillay, et al., *Noisy
  intermediate-scale quantum simulation of the one-dimensional wave equation*, arXiv:2402.19247
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-- When `1 ≤ i₀ + s`, the half-open natural interval `[i₀, i₀ + s)` of cardinality `s` coincides
with the closed interval `[i₀, i₀ + s - 1]`. -/
theorem Ico_add_eq_Icc_sub_one {i₀ s : ℕ} (h : 1 ≤ i₀ + s) :
    Finset.Ico i₀ (i₀ + s) = Finset.Icc i₀ (i₀ + s - 1) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- The $n$-bit binary representation of a natural number `i`, sending bit position `r : Fin n`
to `i.testBit r`. -/
@[expose] def binVec (n i : ℕ) : Fin n → Bool := fun r ↦ i.testBit r.val

theorem binVec_def (n i : ℕ) : binVec n i = fun r ↦ i.testBit r.val := rfl

@[simp, grind =]
theorem binVec_apply (n i : ℕ) (r : Fin n) : binVec n i r = i.testBit r.val := rfl

@[simp]
theorem binVec_zero (n : ℕ) : binVec n 0 = fun _ ↦ false := by
  ext r
  simp

/-- The natural number $\sum_{r = 0}^{n - 1} x_r 2^r$ represented in binary by an $n$-bit vector
`x : Fin n → Bool`. -/
@[expose] def ofBoolVec {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ r : Fin n, (x r).toNat * 2 ^ (r : ℕ)

theorem ofBoolVec_def {n : ℕ} (x : Fin n → Bool) :
    ofBoolVec x = ∑ r : Fin n, (x r).toNat * 2 ^ (r : ℕ) := rfl

@[simp]
theorem ofBoolVec_zero_dim (x : Fin 0 → Bool) : ofBoolVec x = 0 := by
  simp [ofBoolVec_def]

@[simp]
theorem ofBoolVec_const_false (n : ℕ) : ofBoolVec (fun _ : Fin n ↦ false) = 0 := by
  simp [ofBoolVec_def]

/-- Recursive decomposition of `ofBoolVec` into its least significant bit and shifted tail. -/
theorem ofBoolVec_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    ofBoolVec x = (x 0).toNat + 2 * ofBoolVec (fun r : Fin n ↦ x r.succ) := by
  rw [ofBoolVec_def, Fin.sum_univ_succ, ofBoolVec_def, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pow_succ']
  ring

/-- Every $n$-bit vector represents a natural number strictly below `2 ^ n`. -/
theorem ofBoolVec_lt_two_pow {n : ℕ} (x : Fin n → Bool) : ofBoolVec x < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofBoolVec_succ, pow_succ']
    have h0 : (x 0).toNat ≤ 1 := Bool.toNat_le (x 0)
    have h1 : ofBoolVec (fun r : Fin n ↦ x r.succ) < 2 ^ n := ih _
    omega

private lemma binVec_succ_zero (n i : ℕ) : binVec (n + 1) i 0 = decide (i % 2 = 1) := by
  simp [binVec_apply, Nat.testBit_zero]

private lemma binVec_succ_succ (n i : ℕ) (r : Fin n) :
    binVec (n + 1) i r.succ = binVec n (i / 2) r := by
  simp [binVec_apply, Nat.testBit_succ]

/-- Taking the $n$-bit binary vector of `ofBoolVec x` recovers `x`. -/
@[simp]
theorem binVec_ofBoolVec {n : ℕ} (x : Fin n → Bool) : binVec n (ofBoolVec x) = x := by
  induction n with
  | zero =>
    ext r
    exact Fin.elim0 r
  | succ n ih =>
    ext r
    refine Fin.cases ?_ ?_ r
    · rw [binVec_succ_zero, ofBoolVec_succ]
      cases x 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      rw [binVec_succ_succ, ofBoolVec_succ]
      have hdiv : ((x 0).toNat + 2 * ofBoolVec (fun r : Fin n ↦ x r.succ)) / 2 =
          ofBoolVec (fun r : Fin n ↦ x r.succ) := by
        cases x 0 <;> simp; omega
      rw [hdiv]
      exact congr_fun (ih (fun r : Fin n ↦ x r.succ)) j

/-- Evaluating `ofBoolVec` on the $n$-bit representation of `i < 2 ^ n` recovers `i`. -/
theorem ofBoolVec_binVec {n i : ℕ} (hi : i < 2 ^ n) : ofBoolVec (binVec n i) = i := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hi
    subst hi
    simp
  | succ n ih =>
    rw [ofBoolVec_succ]
    have hrec : (fun r : Fin n ↦ binVec (n + 1) i r.succ) = binVec n (i / 2) := by
      ext r
      exact binVec_succ_succ n i r
    rw [hrec, ih (by rw [pow_succ'] at hi; omega), binVec_succ_zero]
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod <;>
      simp [hmod] <;> omega

/-- The $n$-bit binary vector map is injective on `{0, ..., 2 ^ n - 1}`. -/
theorem binVec_injOn (n : ℕ) : Set.InjOn (binVec n) (Set.Iio (2 ^ n)) := by
  intro i hi j hj hij
  have hcongr := congrArg ofBoolVec hij
  rwa [ofBoolVec_binVec hi, ofBoolVec_binVec hj] at hcongr

/-- Monotonicity of `ofBoolVec` under coordinatewise implication of `true` bits. -/
theorem ofBoolVec_mono {n : ℕ} {x y : Fin n → Bool} (hxy : ∀ r, x r = true → y r = true) :
    ofBoolVec x ≤ ofBoolVec y := by
  rw [ofBoolVec_def, ofBoolVec_def]
  refine Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ ?_
  cases hx : x r
  · simp
  · simp [hxy r hx]

/-- The canonical bijection between `Fin (2 ^ n)` and $n$-bit Boolean vectors `Fin n → Bool`. -/
@[expose] def finTwoPowEquivBoolVec (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun i := binVec n i.val
  invFun x := ⟨ofBoolVec x, ofBoolVec_lt_two_pow x⟩
  left_inv i := by
    ext
    exact ofBoolVec_binVec i.isLt
  right_inv x := binVec_ofBoolVec x

theorem finTwoPowEquivBoolVec_def (n : ℕ) :
    finTwoPowEquivBoolVec n =
      { toFun := fun i ↦ binVec n i.val
        invFun := fun x ↦ ⟨ofBoolVec x, ofBoolVec_lt_two_pow x⟩
        left_inv := fun i ↦ Fin.ext (ofBoolVec_binVec i.isLt)
        right_inv := binVec_ofBoolVec } := rfl

@[simp, grind =]
theorem finTwoPowEquivBoolVec_apply (n : ℕ) (i : Fin (2 ^ n)) :
    finTwoPowEquivBoolVec n i = binVec n i.val := rfl

@[simp, grind =]
theorem coe_finTwoPowEquivBoolVec_symm_apply {n : ℕ} (x : Fin n → Bool) :
    ((finTwoPowEquivBoolVec n).symm x : ℕ) = ofBoolVec x := rfl

/-- For `i < 2 ^ n`, the number of `true` coordinates in `binVec n i` equals `i.popcount`. -/
theorem card_filter_binVec_eq_popcount {n i : ℕ} (hi : i < 2 ^ n) :
    (Finset.univ.filter (fun r : Fin n ↦ binVec n i r = true)).card = i.popcount := by
  rw [Nat.popcount_def]
  refine Finset.card_bij (fun (r : Fin n) _ ↦ (r : ℕ)) ?_ ?_ ?_
  · intro r hr
    have hr' : i.testBit r.val = true := (Finset.mem_filter.mp hr).2
    simpa [Finset.equivBitIndices] using hr'
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro b hb
    have hbit : i.testBit b = true := by
      simpa [Finset.equivBitIndices] using hb
    have hlt : b < n := by
      by_contra hge
      have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
      have hge_i : 2 ^ b ≤ i := Nat.ge_two_pow_of_testBit hbit
      omega
    exact ⟨⟨b, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, rfl⟩

/-- The binomial Hamming weight $h_q(i) = \binom{h(i)}{q}$, where $h(i)$ is the binary popcount
of `i`. -/
@[expose] def popcountChoose (q i : ℕ) : ℕ := i.popcount.choose q

theorem popcountChoose_def (q i : ℕ) : popcountChoose q i = i.popcount.choose q := rfl

theorem choose_popcount_eq_popcountChoose (q i : ℕ) :
    i.popcount.choose q = popcountChoose q i := rfl

@[simp, grind =]
theorem popcountChoose_zero_left (i : ℕ) : popcountChoose 0 i = 1 := by
  simp [popcountChoose_def]

@[simp, grind =]
theorem popcountChoose_one_left (i : ℕ) : popcountChoose 1 i = i.popcount := by
  simp [popcountChoose_def]

@[simp]
theorem popcountChoose_zero_right_of_pos {q : ℕ} (hq : 0 < q) : popcountChoose q 0 = 0 := by
  rw [popcountChoose_def, Nat.popcount_zero]
  exact Nat.choose_eq_zero_of_lt hq

/-- Adding `2 ^ l` to `i < 2 ^ l` sets a fresh leading bit and increases `popcount` by `1`. -/
theorem popcount_two_pow_add {l i : ℕ} (hi : i < 2 ^ l) :
    (2 ^ l + i).popcount = 1 + i.popcount := by
  have hland : 2 ^ l &&& i = 0 := by
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_false_imp,
      decide_eq_true_eq]
    rintro rfl
    cases hbit : i.testBit l with
    | false => rfl
    | true => exact absurd (Nat.ge_two_pow_of_testBit hbit) (by omega)
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hland, Nat.popcount_two_pow]

/-- Pascal-type recurrence for `popcountChoose` across powers of two: when `1 ≤ q` and
`i < 2 ^ l`, `popcountChoose q (2 ^ l + i) = popcountChoose q i + popcountChoose (q - 1) i`. -/
theorem popcountChoose_two_pow_add {q l i : ℕ} (hq : 1 ≤ q) (hi : i < 2 ^ l) :
    popcountChoose q (2 ^ l + i) = popcountChoose q i + popcountChoose (q - 1) i := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [popcountChoose_def, popcount_two_pow_add hi, add_comm 1 i.popcount, Nat.choose_succ_succ,
    add_comm, popcountChoose_def, popcountChoose_def, add_tsub_cancel_right]

end PaperLib.Nat

open Subcube

namespace PaperLib.Subcube

section Slices

variable {ι : Type*}

/-- The coordinate $(|\iota| - 1)$-cube slice `{x : ι → Bool | x r = b}` fixing coordinate `r`
to `b`. -/
noncomputable def hypercubeSlice [Fintype ι] (r : ι) (b : Bool) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter (fun x : ι → Bool ↦ x r = b)

theorem hypercubeSlice_def [Fintype ι] (r : ι) (b : Bool) :
    hypercubeSlice r b =
      (by classical exact Finset.univ.filter (fun x : ι → Bool ↦ x r = b)) := by rfl

@[simp, grind =]
theorem mem_hypercubeSlice_iff [Fintype ι] {r : ι} {b : Bool} {x : ι → Bool} :
    x ∈ hypercubeSlice r b ↔ x r = b := by
  classical
  simp [hypercubeSlice_def]

/-- As a set of vertices, `hypercubeSlice r b` coincides with the `(r, b)`-facet of `⊤`. -/
theorem coe_hypercubeSlice_eq_verts_facet_top [Fintype ι] (r : ι) (b : Bool) :
    (hypercubeSlice r b : Set (ι → Bool)) = ((⊤ : Subcube ι).facet r b).verts := by
  ext x
  rw [Finset.mem_coe, mem_hypercubeSlice_iff, mem_verts_iff]
  constructor
  · intro hxr i b' hfb
    by_cases hir : i = r
    · subst hir
      rw [facet_apply_self] at hfb
      cases hfb
      exact hxr
    · rw [facet_apply_of_ne hir, top_apply] at hfb
      cases hfb
  · intro hx
    exact hx r b (facet_apply_self ⊤ r b)

/-- The coordinate slice `S(r, b) = {x ∈ S | x r = b}` of a finite vertex set `S`. -/
@[expose] def vertexSlice (S : Finset (ι → Bool)) (r : ι) (b : Bool) : Finset (ι → Bool) :=
  S.filter (fun x ↦ x r = b)

theorem vertexSlice_def (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    vertexSlice S r b = S.filter (fun x ↦ x r = b) := rfl

@[simp, grind =]
theorem mem_vertexSlice_iff {S : Finset (ι → Bool)} {r : ι} {b : Bool} {x : ι → Bool} :
    x ∈ vertexSlice S r b ↔ x ∈ S ∧ x r = b := by
  simp [vertexSlice_def]

/-- Intersecting `S` with `hypercubeSlice r b` recovers `vertexSlice S r b`. -/
theorem vertexSlice_eq_inter_hypercubeSlice [Fintype ι] [DecidableEq (ι → Bool)]
    (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    vertexSlice S r b = S ∩ hypercubeSlice r b := by
  ext x
  simp

/-- Complementary coordinate slices `S(r, b)` and `S(r, !b)` are disjoint. -/
theorem disjoint_vertexSlice (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    Disjoint (vertexSlice S r b) (vertexSlice S r (!b)) := by
  rw [Finset.disjoint_left]
  intro x hxb hxnb
  simp only [mem_vertexSlice_iff] at hxb hxnb
  rw [hxb.2] at hxnb
  cases b <;> simp at hxnb

/-- Complementary coordinate slices `S(r, b)` and `S(r, !b)` cover `S`. -/
theorem vertexSlice_union_not [DecidableEq (ι → Bool)]
    (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    vertexSlice S r b ∪ vertexSlice S r (!b) = S := by
  ext x
  simp only [Finset.mem_union, mem_vertexSlice_iff]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    cases hxr : x r <;> cases b <;> simp [hx]

/-- Every finite set `S` splits in cardinality into `S(r, b)` and `S(r, !b)`. -/
theorem card_vertexSlice_add_not (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    (vertexSlice S r b).card + (vertexSlice S r (!b)).card = S.card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_vertexSlice S r b), vertexSlice_union_not]

/-- Any subset `S` of `ι → Bool` of size at least `2` splits nontrivially along some coordinate
`r : ι`. -/
theorem exists_coord_vertexSlice_nonempty {S : Finset (ι → Bool)} (hS : 2 ≤ S.card) :
    ∃ r : ι, (vertexSlice S r false).Nonempty ∧ (vertexSlice S r true).Nonempty := by
  obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hex : ∃ r : ι, x r ≠ y r := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨r, hxy⟩ := hex
  refine ⟨r, ?_⟩
  cases hxr : x r <;> cases hyr : y r
  · exact absurd (hxr.trans hyr.symm) hxy
  · exact ⟨⟨x, mem_vertexSlice_iff.mpr ⟨hx, hxr⟩⟩, ⟨y, mem_vertexSlice_iff.mpr ⟨hy, hyr⟩⟩⟩
  · exact ⟨⟨y, mem_vertexSlice_iff.mpr ⟨hy, hyr⟩⟩, ⟨x, mem_vertexSlice_iff.mpr ⟨hx, hxr⟩⟩⟩
  · exact absurd (hxr.trans hyr.symm) hxy

/-- Graph isomorphism identifying the induced subgraph on a coordinate slice `B_{n+1}(r, b)` with
the $n$-dimensional hypercube graph `SimpleGraph.hypercubeGraph n`. -/
@[expose] def hypercubeSliceGraphIso {n : ℕ} (r : Fin (n + 1)) (b : Bool) :
    (SimpleGraph.hypercubeGraph (n + 1)).induce {x : Fin (n + 1) → Bool | x r = b} ≃g
      SimpleGraph.hypercubeGraph n where
  toFun x := fun j : Fin n ↦ x.val (r.succAbove j)
  invFun y := ⟨Fin.insertNth r b y, by simp⟩
  left_inv x := by
    ext i
    have hx : x.val r = b := x.property
    rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
    · simp [hx]
    · simp
  right_inv y := by
    ext j
    simp
  map_rel_iff' {x₁ x₂} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      SimpleGraph.hypercubeGraph_adj_iff_existsUnique]
    have hx₁ : x₁.val r = b := x₁.property
    have hx₂ : x₂.val r = b := x₂.property
    constructor
    · rintro ⟨j, hj, huniq⟩
      refine ⟨r.succAbove j, hj, fun i hi ↦ ?_⟩
      rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j', rfl⟩
      · exact absurd (hx₁.trans hx₂.symm) hi
      · exact congrArg r.succAbove (huniq j' hi)
    · rintro ⟨i, hi, huniq⟩
      rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
      · exact absurd (hx₁.trans hx₂.symm) hi
      · refine ⟨j, hi, fun j' hj' ↦ ?_⟩
        exact Fin.succAbove_right_injective (huniq (r.succAbove j') hj')

theorem hypercubeSliceGraphIso_def {n : ℕ} (r : Fin (n + 1)) (b : Bool) :
    (hypercubeSliceGraphIso r b : _ → Fin n → Bool) =
      fun x j ↦ x.val (r.succAbove j) := rfl

@[simp]
theorem hypercubeSliceGraphIso_apply {n : ℕ} (r : Fin (n + 1)) (b : Bool)
    (x : {x : Fin (n + 1) → Bool | x r = b}) (j : Fin n) :
    hypercubeSliceGraphIso r b x j = x.val (r.succAbove j) := rfl

@[simp]
theorem coe_hypercubeSliceGraphIso_symm_apply {n : ℕ} (r : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    ((hypercubeSliceGraphIso r b).symm y).val = Fin.insertNth r b y := rfl

end Slices

section SubcubeCharacterizations

/-- A subset `T` of `Fin n → Bool` is the vertex set of a $q$-dimensional subcube if and only if
it is obtained by fixing a bit pattern `b : Q → Bool` on a set `Q` of coordinates satisfying
`Q.card + q = n`. -/
theorem exists_dim_eq_and_verts_eq_iff_add {n q : ℕ} (T : Set (Fin n → Bool)) :
    (∃ c : Subcube (Fin n), c.dim = q ∧ c.verts = T) ↔
      ∃ (Q : Finset (Fin n)) (b : Q → Bool),
        Q.card + q = n ∧ T = {x : Fin n → Bool | ∀ i : Q, x i.val = b i} := by
  constructor
  · rintro ⟨c, hdim, rfl⟩
    have hc : c.IsFiniteDim := isFiniteDim_of_finite c
    let Q : Finset (Fin n) := hc.freeFinsetᶜ
    refine ⟨Q, fun i ↦ c.lowerVertex i.val, ?_, ?_⟩
    · have hcard : Q.card + hc.freeFinset.card = n := by
        simp [Q, Fintype.card_fin]
      rwa [hc.card_freeFinset, hdim] at hcard
    · ext x
      simp only [mem_verts_iff, Set.mem_ofPred_eq, Subtype.forall]
      constructor
      · intro hx i hi
        have hnotfree : i ∉ c.freeSet := by
          simpa [Q, mem_freeFinset_iff hc] using hi
        rw [mem_freeSet_iff] at hnotfree
        cases hci : c i with
        | none => exact absurd hci hnotfree
        | some b₀ => simpa [lowerVertex_apply, hci] using hx i b₀ hci
      · intro hx i b₀ hci
        have hiQ : i ∈ Q := by simp [Q, mem_freeFinset_iff hc, hci]
        simpa [lowerVertex_apply, hci] using hx i hiQ
  · rintro ⟨Q, b, hcard, rfl⟩
    let x₀ : Fin n → Bool := fun i ↦ if hi : i ∈ Q then b ⟨i, hi⟩ else false
    let c : Subcube (Fin n) := ofVertexFinset x₀ Qᶜ
    refine ⟨c, ?_, ?_⟩
    · have hcompl : Qᶜ.card + Q.card = n := by simp [Fintype.card_fin]
      rw [dim_ofVertexFinset]
      omega
    · ext x
      rw [mem_verts_ofVertexFinset_iff]
      simp only [Finset.mem_compl, not_not, Set.mem_ofPred_eq, Subtype.forall]
      constructor <;> (intro hx i hi; simpa [x₀, hi] using hx i hi)

/-- When `q ≤ n`, $q$-dimensional subcubes of `Fin n → Bool` are precisely subsets obtained by
fixing $n - q$ bit positions to a prescribed bit pattern. -/
theorem exists_dim_eq_and_verts_eq_iff {n q : ℕ} (hq : q ≤ n) (T : Set (Fin n → Bool)) :
    (∃ c : Subcube (Fin n), c.dim = q ∧ c.verts = T) ↔
      ∃ (Q : Finset (Fin n)) (b : Q → Bool),
        Q.card = n - q ∧ T = {x : Fin n → Bool | ∀ i : Q, x i.val = b i} := by
  rw [exists_dim_eq_and_verts_eq_iff_add]
  refine exists_congr fun Q ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ ?_
  have hle : Q.card ≤ n := by simpa using Finset.card_le_univ Q
  omega

/-- On a finite coordinate set `ι`, `⊤` is the unique subcube of full dimension `Fintype.card ι`. -/
theorem dim_eq_card_iff_eq_top {ι : Type*} [Fintype ι] {c : Subcube ι} :
    c.dim = Fintype.card ι ↔ c = ⊤ := by
  constructor
  · intro hdim
    apply IsFiniteDim.eq_of_le_of_dim_eq (isFiniteDim_of_finite ⊤) le_top
    rw [hdim, dim_top]
  · rintro rfl
    exact dim_top

/-- Each coordinate facet `(⊤ : Subcube (Fin n)).facet r b` has dimension `n - 1`. -/
@[simp]
theorem dim_facet_top {n : ℕ} (r : Fin n) (b : Bool) :
    ((⊤ : Subcube (Fin n)).facet r b).dim = n - 1 := by
  have hr : r ∈ (⊤ : Subcube (Fin n)).freeSet := by simp
  have h := IsFiniteDim.dim_facet_of_mem_freeSet (isFiniteDim_of_finite ⊤) hr b
  rw [dim_top, Fintype.card_fin] at h
  omega

/-- On a finite coordinate set, $0$-dimensional subcubes are precisely vertex singletons. -/
theorem dim_eq_zero_iff_exists_vertex {ι : Type*} [Finite ι] {c : Subcube ι} :
    c.dim = 0 ↔ ∃ x : ι → Bool, c = vertex x :=
  (isFiniteDim_of_finite c).dim_eq_zero_iff

private lemma lowerVertex_adj_upperVertex_of_dim_eq_one {n : ℕ} {c : Subcube (Fin n)}
    (hc : c.dim = 1) : (SimpleGraph.hypercubeGraph n).Adj c.lowerVertex c.upperVertex := by
  rw [SimpleGraph.hypercubeGraph_adj_iff_existsUnique]
  have hfin : c.IsFiniteDim := isFiniteDim_of_finite c
  have hcard : hfin.freeFinset.card = 1 := by rw [hfin.card_freeFinset, hc]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hr_none : c r = none := by
    have : r ∈ hfin.freeFinset := by simp [hr]
    simpa [mem_freeFinset_iff hfin] using this
  refine ⟨r, ?_, fun i hi ↦ ?_⟩
  · simp [lowerVertex_apply, upperVertex_apply, hr_none]
  · by_contra hir
    have hinot : i ∉ hfin.freeFinset := by simp [hr, hir]
    have hinone : c i ≠ none := by simpa [mem_freeFinset_iff hfin] using hinot
    cases hci : c i with
    | none => exact absurd hci hinone
    | some b => exact hi (by simp [lowerVertex_apply, upperVertex_apply, hci])

private lemma vertex_sup_vertex_eq_of_dim_eq_one {n : ℕ} {c : Subcube (Fin n)} :
    vertex c.lowerVertex ⊔ vertex c.upperVertex = c := by
  refine Subcube.ext fun i ↦ ?_
  cases hci : c i with
  | none =>
    have hne : vertex c.lowerVertex i ≠ vertex c.upperVertex i := by
      simp [lowerVertex_apply, upperVertex_apply, hci]
    exact sup_apply_of_ne hne
  | some b =>
    have heq : vertex c.lowerVertex i = vertex c.upperVertex i := by
      simp [lowerVertex_apply, upperVertex_apply, hci]
    rw [sup_apply_of_eq heq]
    simp [lowerVertex_apply, hci]

/-- Every $1$-dimensional subcube of `Fin n → Bool` has vertex set `{c.lowerVertex, c.upperVertex}`.
-/
theorem verts_eq_pair_of_dim_eq_one {n : ℕ} {c : Subcube (Fin n)} (hc : c.dim = 1) :
    c.verts = {c.lowerVertex, c.upperVertex} := by
  have hfin : c.IsFiniteDim := isFiniteDim_of_finite c
  have hcard : hfin.freeFinset.card = 1 := by rw [hfin.card_freeFinset, hc]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hall : ∀ i ≠ r, x i = c.lowerVertex i := by
      intro i hir
      have hinot : i ∉ hfin.freeFinset := by simp [hr, hir]
      have hinone : c i ≠ none := by simpa [mem_freeFinset_iff hfin] using hinot
      cases hci : c i with
      | none => exact absurd hci hinone
      | some b =>
        have hxb : x i = b := mem_verts_iff.mp hx i b hci
        simpa [lowerVertex_apply, hci] using hxb
    have hr_none : c r = none := by
      have : r ∈ hfin.freeFinset := by simp [hr]
      simpa [mem_freeFinset_iff hfin] using this
    cases hxr : x r
    · left
      ext i
      by_cases hir : i = r
      · subst hir
        simp [lowerVertex_apply, hr_none, hxr]
      · exact hall i hir
    · right
      ext i
      by_cases hir : i = r
      · subst hir
        simp [upperVertex_apply, hr_none, hxr]
      · have heq : c.lowerVertex i = c.upperVertex i := by
          have hinot : i ∉ hfin.freeFinset := by simp [hr, hir]
          have hinone : c i ≠ none := by simpa [mem_freeFinset_iff hfin] using hinot
          cases hci : c i with
          | none => exact absurd hci hinone
          | some b => simp [lowerVertex_apply, upperVertex_apply, hci]
        rw [← heq]
        exact hall i hir
  · rintro (rfl | rfl)
    · exact lowerVertex_mem_verts c
    · exact upperVertex_mem_verts c

/-- Canonical bijection between $1$-dimensional subcubes of `Fin n → Bool` and edges of the
hypercube graph `SimpleGraph.hypercubeGraph n`. -/
noncomputable def dimOneEquivEdgeFinset (n : ℕ) :
    {c : Subcube (Fin n) // c.dim = 1} ≃ (SimpleGraph.hypercubeGraph n).edgeFinset where
  toFun c :=
    ⟨s(c.val.lowerVertex, c.val.upperVertex),
      SimpleGraph.mem_edgeFinset.mpr
        (by simpa using lowerVertex_adj_upperVertex_of_dim_eq_one c.property)⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun x y ↦ vertex x ⊔ vertex y, fun x y ↦ sup_comm _ _⟩ e.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (SimpleGraph.hypercubeGraph n).Adj x y := by
          simpa [SimpleGraph.mem_edgeFinset] using he
        exact (dim_vertex_sup_vertex_eq_one_iff.mpr
          ((SimpleGraph.hypercubeGraph_adj_iff_existsUnique).mp hadj)).2⟩
  left_inv c := by
    ext1
    exact vertex_sup_vertex_eq_of_dim_eq_one
  right_inv e := by
    rcases e with ⟨e, he⟩
    ext1
    induction e using Sym2.ind with
    | _ x y =>
      dsimp only [Sym2.lift_mk]
      have hadj : (SimpleGraph.hypercubeGraph n).Adj x y := by
        simpa [SimpleGraph.mem_edgeFinset] using he
      have hdim : (vertex x ⊔ vertex y).dim = 1 :=
        (dim_vertex_sup_vertex_eq_one_iff.mpr
          ((SimpleGraph.hypercubeGraph_adj_iff_existsUnique).mp hadj)).2
      have hpair := verts_eq_pair_of_dim_eq_one hdim
      have hx : x ∈ ({(vertex x ⊔ vertex y).lowerVertex,
          (vertex x ⊔ vertex y).upperVertex} : Set (Fin n → Bool)) := by
        rw [← hpair]
        exact verts_subset_verts_sup_left (vertex x) (vertex y) (by simp)
      have hy : y ∈ ({(vertex x ⊔ vertex y).lowerVertex,
          (vertex x ⊔ vertex y).upperVertex} : Set (Fin n → Bool)) := by
        rw [← hpair]
        exact verts_subset_verts_sup_right (vertex x) (vertex y) (by simp)
      have hxy_ne : x ≠ y := hadj.ne
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy_ne
      · rw [← hx, ← hy]
      · rw [← hx, ← hy, Sym2.eq_swap]
      · exact absurd (hx.trans hy.symm) hxy_ne

theorem dimOneEquivEdgeFinset_def {n : ℕ} (c : {c : Subcube (Fin n) // c.dim = 1}) :
    ((dimOneEquivEdgeFinset n c : (SimpleGraph.hypercubeGraph n).edgeFinset) :
      Sym2 (Fin n → Bool)) = s(c.val.lowerVertex, c.val.upperVertex) := by rfl

@[simp]
theorem coe_dimOneEquivEdgeFinset_apply {n : ℕ} (c : {c : Subcube (Fin n) // c.dim = 1}) :
    ((dimOneEquivEdgeFinset n c : (SimpleGraph.hypercubeGraph n).edgeFinset) :
      Sym2 (Fin n → Bool)) = s(c.val.lowerVertex, c.val.upperVertex) := by rfl

@[simp]
theorem coe_dimOneEquivEdgeFinset_symm_mk {n : ℕ} (x y : Fin n → Bool)
    (he : s(x, y) ∈ (SimpleGraph.hypercubeGraph n).edgeFinset) :
    ((dimOneEquivEdgeFinset n).symm ⟨s(x, y), he⟩ : Subcube (Fin n)) =
      vertex x ⊔ vertex y := by rfl

end SubcubeCharacterizations

end PaperLib.Subcube
