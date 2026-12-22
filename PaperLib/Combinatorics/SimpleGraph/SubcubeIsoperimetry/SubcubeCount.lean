module

public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube

/-!
# Contained Subcube Counts, Initial Binary Segments, and Three-Term Decomposition

This module formalizes the contained $q$-subcube count $m_q(S)$, the extremal subcube count
$m_q(k, n)$, the exact initial-segment identity $m_q(S^*_{k, n}) = \sum_{j = 0}^{k - 1} h_q(j)$,
and the three-term coordinate-slice decomposition of $m_q(S)$.

## Main definitions

* `PaperLib.Subcube.containedSubcubes`, `PaperLib.Subcube.containedSubcubeCount`,
  `PaperLib.Subcube.maxContainedSubcubeCount`: contained $q$-subcubes and extremal count
  $m_q(k, n)$.
* `PaperLib.Subcube.initialBinFinset`: initial binary segment $S^*_{k, n}$ of `Fin n → Bool`.
* `PaperLib.Subcube.IsExactThreeTermDecomp`: exactness of the three-term coordinate-slice
  decomposition.

## Main results

* `PaperLib.Subcube.containedSubcubeCount_one_eq_card_edgeFinset_filter`: identification of
  $m_1(S)$ with induced hypercube edges.
* `PaperLib.Subcube.containedSubcubeCount_initialBinFinset`: exact count
  $m_q(S^*_{k, n}) = \sum_{j = 0}^{k - 1} h_q(j)$ for $k \le 2^n$.
* `PaperLib.Subcube.containedSubcubeCount_le_three_term`: three-term coordinate-slice upper bound
  on $m_q(S)$ for $q \ge 1$.

## References

* B. Bollobás and A. J. Radcliffe, *Isoperimetric Inequalities for Faces of the Cube and the Grid*,
  European J. Combin. 11(4), 323–333 (1990), DOI: 10.1016/s0195-6698(13)80134-5.
* S. Hart, *A note on the edges of the n-cube*, Discrete Math. 14(2), 157–163 (1976),
  DOI: 10.1016/0012-365x(76)90058-3.
* K. Engel, *An Erdös-Ko-Rado theorem for the subcubes of a cube*, Combinatorica 4(2–3),
  133–140 (1984), DOI: 10.1007/bf02579213.
* S. Jukna, *Extremal Combinatorics*, Springer (2011), DOI: 10.1007/978-3-642-17364-6.
* Hans Ulrich Simon, *A Note on the Subcubes of the $n$-Cube*, arXiv:2405.19066 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Subcube

namespace PaperLib.Subcube

section ContainedSubcubes

variable {ι : Type*} [Fintype ι]

/-- The finset of $q$-dimensional subcubes of `ι → Bool` whose vertex sets lie in `S`. -/
noncomputable def containedSubcubes (q : ℕ) (S : Finset (ι → Bool)) : Finset (Subcube ι) := by
  classical
  exact Finset.univ.filter (fun c : Subcube ι ↦ c.dim = q ∧ c.verts ⊆ (S : Set (ι → Bool)))

theorem containedSubcubes_def (q : ℕ) (S : Finset (ι → Bool)) :
    containedSubcubes q S =
      (by classical
          exact Finset.univ.filter
            (fun c : Subcube ι ↦ c.dim = q ∧ c.verts ⊆ (S : Set (ι → Bool)))) := by rfl

@[simp, grind =]
theorem mem_containedSubcubes_iff {q : ℕ} {S : Finset (ι → Bool)} {c : Subcube ι} :
    c ∈ containedSubcubes q S ↔ c.dim = q ∧ c.verts ⊆ (S : Set (ι → Bool)) := by
  classical
  simp [containedSubcubes]

/-- Monotonicity of `containedSubcubes` in the ambient vertex set `S`. -/
theorem containedSubcubes_mono {q : ℕ} {S T : Finset (ι → Bool)} (hST : S ⊆ T) :
    containedSubcubes q S ⊆ containedSubcubes q T := by
  intro c hc
  rw [mem_containedSubcubes_iff] at hc ⊢
  exact ⟨hc.1, hc.2.trans (Finset.coe_subset.mpr hST)⟩

@[simp]
theorem containedSubcubes_empty (q : ℕ) : containedSubcubes q (∅ : Finset (ι → Bool)) = ∅ := by
  ext c
  simp only [mem_containedSubcubes_iff, Finset.coe_empty, Set.subset_empty_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro _
  exact (verts_nonempty c).ne_empty

/-- The number $m_q(S)$ of $q$-dimensional subcubes of `ι → Bool` contained in `S`. -/
noncomputable def containedSubcubeCount (q : ℕ) (S : Finset (ι → Bool)) : ℕ :=
  (containedSubcubes q S).card

theorem containedSubcubeCount_def (q : ℕ) (S : Finset (ι → Bool)) :
    containedSubcubeCount q S = (containedSubcubes q S).card := by rfl

/-- Monotonicity of `containedSubcubeCount` in the vertex set `S`. -/
theorem containedSubcubeCount_mono {q : ℕ} {S T : Finset (ι → Bool)} (hST : S ⊆ T) :
    containedSubcubeCount q S ≤ containedSubcubeCount q T :=
  Finset.card_le_card (containedSubcubes_mono hST)

@[simp]
theorem containedSubcubeCount_empty (q : ℕ) :
    containedSubcubeCount q (∅ : Finset (ι → Bool)) = 0 := by
  simp [containedSubcubeCount_def]

/-- No vertex set of cardinality strictly below `2 ^ q` can contain a $q$-dimensional subcube. -/
theorem containedSubcubeCount_eq_zero_of_card_lt {q : ℕ} {S : Finset (ι → Bool)}
    (hS : S.card < 2 ^ q) : containedSubcubeCount q S = 0 := by
  rw [containedSubcubeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_containedSubcubes_iff] at hc
  have hncard : c.verts.ncard ≤ (S : Set (ι → Bool)).ncard :=
    Set.ncard_le_ncard hc.2 (Set.toFinite _)
  rw [(isFiniteDim_of_finite c).ncard_verts, hc.1, Set.ncard_coe_finset] at hncard
  omega

/-- Every vertex set `S` contains exactly `S.card` subcubes of dimension `0`. -/
@[simp]
theorem containedSubcubeCount_zero (S : Finset (ι → Bool)) :
    containedSubcubeCount 0 S = S.card := by
  rw [containedSubcubeCount_def]
  refine Finset.card_bij (fun (c : Subcube ι) _ ↦ c.lowerVertex) ?_ ?_ ?_
  · intro c hc
    rw [mem_containedSubcubes_iff] at hc
    exact hc.2 (lowerVertex_mem_verts c)
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [mem_containedSubcubes_iff] at hc₁ hc₂
    obtain ⟨x₁, rfl⟩ := dim_eq_zero_iff_exists_vertex.mp hc₁.1
    obtain ⟨x₂, rfl⟩ := dim_eq_zero_iff_exists_vertex.mp hc₂.1
    have hx : x₁ = x₂ := by
      ext i
      simpa [lowerVertex_apply] using congr_fun heq i
    rw [hx]
  · intro x hx
    exact ⟨vertex x, mem_containedSubcubes_iff.mpr ⟨dim_vertex x, by simp [hx]⟩,
      by ext i; simp [lowerVertex_apply]⟩

/-- A singleton vertex set contains `1` subcube of dimension `0` and `0` of higher dimension. -/
@[simp]
theorem containedSubcubeCount_singleton (q : ℕ) (x : ι → Bool) :
    containedSubcubeCount q ({x} : Finset (ι → Bool)) = if q = 0 then 1 else 0 := by
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine containedSubcubeCount_eq_zero_of_card_lt ?_
    rw [Finset.card_singleton]
    exact Nat.one_lt_two_pow (Nat.succ_ne_zero q)

/-- The entire hypercube `Finset.univ` contains `(|ι|.choose q) * 2 ^ (|ι| - q)` subcubes of
dimension `q`. -/
@[simp]
theorem containedSubcubeCount_univ [DecidableEq ι] (q : ℕ) :
    containedSubcubeCount q (Finset.univ : Finset (ι → Bool)) =
      (Fintype.card ι).choose q * 2 ^ (Fintype.card ι - q) := by
  have heq : containedSubcubes q (Finset.univ : Finset (ι → Bool)) =
      Finset.univ.filter (fun c : Subcube ι ↦ c.dim = q) := by
    ext c
    simp
  rw [containedSubcubeCount_def, heq, card_filter_dim_eq]

/-- For `q = 1`, `containedSubcubeCount 1 S` counts the hypercube edges whose endpoints both lie
in `S`. -/
theorem containedSubcubeCount_one_eq_card_edgeFinset_filter {n : ℕ} (S : Finset (Fin n → Bool)) :
    containedSubcubeCount 1 S =
      ((SimpleGraph.hypercubeGraph n).edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card := by
  rw [containedSubcubeCount_def]
  refine Finset.card_bij
    (fun (c : Subcube (Fin n)) hc ↦
      (dimOneEquivEdgeFinset n ⟨c, (mem_containedSubcubes_iff.mp hc).1⟩).val) ?_ ?_ ?_
  · intro c hc
    have hc' := mem_containedSubcubes_iff.mp hc
    refine Finset.mem_filter.mpr ⟨(dimOneEquivEdgeFinset n ⟨c, hc'.1⟩).property, ?_⟩
    intro x hx
    rw [coe_dimOneEquivEdgeFinset_apply, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hc'.2 (lowerVertex_mem_verts c)
    · exact hc'.2 (upperVertex_mem_verts c)
  · intro c₁ hc₁ c₂ hc₂ heq
    have hsub : (⟨c₁, (mem_containedSubcubes_iff.mp hc₁).1⟩ :
        {c : Subcube (Fin n) // c.dim = 1}) =
        ⟨c₂, (mem_containedSubcubes_iff.mp hc₂).1⟩ :=
      (dimOneEquivEdgeFinset n).injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_edge, heS⟩
    let c := (dimOneEquivEdgeFinset n).symm ⟨e, he_edge⟩
    have hc_mem : c.val ∈ containedSubcubes 1 S := by
      rw [mem_containedSubcubes_iff]
      refine ⟨c.property, ?_⟩
      rw [verts_eq_pair_of_dim_eq_one c.property]
      have hsym : s(c.val.lowerVertex, c.val.upperVertex) = e :=
        (coe_dimOneEquivEdgeFinset_apply c).symm.trans
          (congrArg Subtype.val ((dimOneEquivEdgeFinset n).apply_symm_apply ⟨e, he_edge⟩))
      rintro x (rfl | rfl)
      · exact heS _ (hsym ▸ Sym2.mem_mk_left _ _)
      · exact heS _ (hsym ▸ Sym2.mem_mk_right _ _)
    exact ⟨c.val, hc_mem,
      congrArg Subtype.val ((dimOneEquivEdgeFinset n).apply_symm_apply ⟨e, he_edge⟩)⟩

end ContainedSubcubes

section ExtremalAndInitialSegment

/-- The maximum number $m_q(k, n)$ of $q$-dimensional subcubes contained in a $k$-element subset
of `Fin n → Bool`. -/
noncomputable def maxContainedSubcubeCount (q k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).powersetCard k).sup (containedSubcubeCount q)

theorem maxContainedSubcubeCount_def (q k n : ℕ) :
    maxContainedSubcubeCount q k n =
      ((Finset.univ : Finset (Fin n → Bool)).powersetCard k).sup
        (containedSubcubeCount q) := by rfl

/-- Every $k$-element subset `S` of `Fin n → Bool` contains at most
`maxContainedSubcubeCount q k n` subcubes of dimension `q`. -/
theorem containedSubcubeCount_le_maxContainedSubcubeCount {q k n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.card = k) : containedSubcubeCount q S ≤ maxContainedSubcubeCount q k n := by
  rw [maxContainedSubcubeCount_def]
  exact Finset.le_sup (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)

/-- For `k ≤ 2 ^ n`, there exists a $k$-element subset of `Fin n → Bool` attaining
`maxContainedSubcubeCount q k n`. -/
theorem exists_card_eq_and_containedSubcubeCount_eq_max {q k n : ℕ} (hk : k ≤ 2 ^ n) :
    ∃ S : Finset (Fin n → Bool),
      S.card = k ∧ containedSubcubeCount q S = maxContainedSubcubeCount q k n := by
  have hne : ((Finset.univ : Finset (Fin n → Bool)).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup _ hne (containedSubcubeCount q)
  exact ⟨S, (Finset.mem_powersetCard.mp hSmem).2, hSmax.symm⟩

/-- For `k ≤ 2 ^ n`, `maxContainedSubcubeCount q k n` equals the supremum of
`containedSubcubeCount q S` over `{S : Finset (Fin n → Bool) | S.card = k}`. -/
theorem maxContainedSubcubeCount_eq_sSup {q k n : ℕ} (hk : k ≤ 2 ^ n) :
    maxContainedSubcubeCount q k n =
      sSup (containedSubcubeCount q '' {S : Finset (Fin n → Bool) | S.card = k}) := by
  obtain ⟨S₀, hS₀card, hS₀eq⟩ := exists_card_eq_and_containedSubcubeCount_eq_max (q := q) hk
  have hbdd : BddAbove (containedSubcubeCount q '' {S : Finset (Fin n → Bool) | S.card = k}) :=
    ⟨maxContainedSubcubeCount q k n, by
      rintro _ ⟨S, hS, rfl⟩
      exact containedSubcubeCount_le_maxContainedSubcubeCount hS⟩
  have hne : (containedSubcubeCount q '' {S : Finset (Fin n → Bool) | S.card = k}).Nonempty :=
    ⟨containedSubcubeCount q S₀, S₀, hS₀card, rfl⟩
  apply le_antisymm
  · rw [← hS₀eq]
    exact le_csSup hbdd ⟨S₀, hS₀card, rfl⟩
  · exact csSup_le hne (by
      rintro _ ⟨S, hS, rfl⟩
      exact containedSubcubeCount_le_maxContainedSubcubeCount hS)

/-- When `k < 2 ^ q`, the extremal subcube count `maxContainedSubcubeCount q k n` vanishes. -/
theorem maxContainedSubcubeCount_eq_zero_of_lt {q k n : ℕ} (hk : k < 2 ^ q) :
    maxContainedSubcubeCount q k n = 0 := by
  rw [maxContainedSubcubeCount_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun S hS ↦ ?_)
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [containedSubcubeCount_eq_zero_of_card_lt (hcard ▸ hk)]

/-- For `q = 0` and `k ≤ 2 ^ n`, every $k$-element subset contains `k` vertices, so
`maxContainedSubcubeCount 0 k n = k`. -/
@[simp]
theorem maxContainedSubcubeCount_zero {k n : ℕ} (hk : k ≤ 2 ^ n) :
    maxContainedSubcubeCount 0 k n = k := by
  obtain ⟨S, hScard, hSmax⟩ := exists_card_eq_and_containedSubcubeCount_eq_max (q := 0) hk
  rw [← hSmax, containedSubcubeCount_zero, hScard]

/-- For `k = 1`, `maxContainedSubcubeCount q 1 n` is `1` when `q = 0` and `0` otherwise. -/
@[simp]
theorem maxContainedSubcubeCount_one_card (q n : ℕ) :
    maxContainedSubcubeCount q 1 n = if q = 0 then 1 else 0 := by
  have hk : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  cases q with
  | zero => simp [maxContainedSubcubeCount_zero hk]
  | succ q =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact maxContainedSubcubeCount_eq_zero_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero q))

/-- For `k = 2 ^ n`, the only $k$-element subset is the entire hypercube, giving
`n.choose q * 2 ^ (n - q)` subcubes of dimension `q`. -/
@[simp]
theorem maxContainedSubcubeCount_two_pow (q n : ℕ) :
    maxContainedSubcubeCount q (2 ^ n) n = n.choose q * 2 ^ (n - q) := by
  have hpow : (Finset.univ : Finset (Fin n → Bool)).powersetCard (2 ^ n) = {Finset.univ} := by
    have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    rw [← hcard, Finset.powersetCard_self]
  rw [maxContainedSubcubeCount_def, hpow, Finset.sup_singleton, containedSubcubeCount_univ,
    Fintype.card_fin]

/-- The initial binary segment $S^*_{k, n} = \{\mathrm{bin}(0), \dots, \mathrm{bin}(k - 1)\}$ of
the $n$-dimensional hypercube. -/
def initialBinFinset (k n : ℕ) : Finset (Fin n → Bool) :=
  (Finset.range k).image (Nat.binVec n)

theorem initialBinFinset_def (k n : ℕ) :
    initialBinFinset k n = (Finset.range k).image (Nat.binVec n) := by rfl

@[simp]
theorem initialBinFinset_zero (n : ℕ) : initialBinFinset 0 n = ∅ := by
  simp [initialBinFinset_def]

@[grind =]
theorem mem_initialBinFinset_iff {k n : ℕ} {x : Fin n → Bool} :
    x ∈ initialBinFinset k n ↔ ∃ j < k, Nat.binVec n j = x := by
  simp [initialBinFinset_def]

/-- When `k ≤ 2 ^ n`, membership of `x` in `initialBinFinset k n` is equivalent to
`Nat.ofBoolVec x < k`. -/
theorem mem_initialBinFinset_iff_ofBoolVec_lt {k n : ℕ} (hk : k ≤ 2 ^ n) {x : Fin n → Bool} :
    x ∈ initialBinFinset k n ↔ Nat.ofBoolVec x < k := by
  rw [mem_initialBinFinset_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rwa [Nat.ofBoolVec_binVec (lt_of_lt_of_le hj hk)]
  · intro hx
    exact ⟨Nat.ofBoolVec x, hx, Nat.binVec_ofBoolVec x⟩

/-- When `k ≤ 2 ^ n`, `initialBinFinset k n` has exact cardinality `k`. -/
@[simp]
theorem card_initialBinFinset {k n : ℕ} (hk : k ≤ 2 ^ n) :
    (initialBinFinset k n).card = k := by
  rw [initialBinFinset_def, Finset.card_image_of_injOn, Finset.card_range]
  refine (Nat.binVec_injOn n).mono fun j hj ↦ ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢
  omega

private lemma ofBoolVec_le_upperVertex {n : ℕ} {c : Subcube (Fin n)} {x : Fin n → Bool}
    (hx : x ∈ c.verts) : Nat.ofBoolVec x ≤ Nat.ofBoolVec c.upperVertex := by
  refine Nat.ofBoolVec_mono fun r hxr ↦ ?_
  cases hcr : c r with
  | none => simp [upperVertex_apply, hcr]
  | some b =>
    have hxb : x r = b := mem_verts_iff.mp hx r b hcr
    rw [hxr] at hxb
    subst hxb
    simp [upperVertex_apply, hcr]

private lemma verts_subset_initialBinFinset_iff {k n : ℕ} (hk : k ≤ 2 ^ n) {c : Subcube (Fin n)} :
    c.verts ⊆ (initialBinFinset k n : Set (Fin n → Bool)) ↔
      c.upperVertex ∈ initialBinFinset k n := by
  constructor
  · intro hsub
    exact hsub (upperVertex_mem_verts c)
  · intro hup x hx
    rw [Finset.mem_coe]
    rw [mem_initialBinFinset_iff_ofBoolVec_lt hk] at hup ⊢
    exact lt_of_le_of_lt (ofBoolVec_le_upperVertex hx) hup

private lemma card_subcubes_with_upperVertex (q : ℕ) {n : ℕ} (y : Fin n → Bool) :
    (Finset.univ.filter (fun c : Subcube (Fin n) ↦ c.dim = q ∧ c.upperVertex = y)).card =
      (Finset.univ.filter (fun r : Fin n ↦ y r = true)).card.choose q := by
  let ones : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ y r = true)
  rw [← Finset.card_powersetCard q ones]
  refine Finset.card_bij
    (fun (c : Subcube (Fin n)) _ ↦ (isFiniteDim_of_finite c).freeFinset) ?_ ?_ ?_
  · intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    rw [Finset.mem_powersetCard]
    refine ⟨fun r hr ↦ ?_, by rw [(isFiniteDim_of_finite c).card_freeFinset, hc'.1]⟩
    have hr_none : c r = none := by
      simpa [mem_freeFinset_iff (isFiniteDim_of_finite c)] using hr
    have hyr : y r = true := by
      rw [← hc'.2, upperVertex_apply, hr_none]
      rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hyr⟩
  · intro c₁ hc₁ c₂ hc₂ hfree
    have hc₁' := (Finset.mem_filter.mp hc₁).2
    have hc₂' := (Finset.mem_filter.mp hc₂).2
    have hy₁ : y ∈ c₁.verts := hc₁'.2 ▸ upperVertex_mem_verts c₁
    have hy₂ : y ∈ c₂.verts := hc₂'.2 ▸ upperVertex_mem_verts c₂
    rw [← ofVertexFinset_mem_verts_freeFinset hy₁ (isFiniteDim_of_finite c₁),
      ← ofVertexFinset_mem_verts_freeFinset hy₂ (isFiniteDim_of_finite c₂), hfree]
  · intro σ hσ
    rw [Finset.mem_powersetCard] at hσ
    let c : Subcube (Fin n) := ofVertexFinset y σ
    have hup : c.upperVertex = y := by
      ext r
      by_cases hr : r ∈ σ
      · have hyr : y r = true := (Finset.mem_filter.mp (hσ.1 hr)).2
        simp [c, upperVertex_apply, ofVertexFinset_apply_of_mem hr, hyr]
      · simp [c, upperVertex_apply, ofVertexFinset_apply_of_notMem hr]
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩, ?_⟩
    · simp [c, dim_ofVertexFinset, hσ.2, hup]
    · ext r
      rw [mem_freeFinset_iff (isFiniteDim_of_finite c)]
      by_cases hr : r ∈ σ
      · simp [c, ofVertexFinset_apply_of_mem hr, hr]
      · simp [c, ofVertexFinset_apply_of_notMem hr, hr]

/-- For `k ≤ 2 ^ n`, the number of $q$-dimensional subcubes contained in the initial binary segment
`initialBinFinset k n` equals `∑ j ∈ Finset.range k, Nat.popcountChoose q j`. -/
theorem containedSubcubeCount_initialBinFinset {q k n : ℕ} (hk : k ≤ 2 ^ n) :
    containedSubcubeCount q (initialBinFinset k n) =
      ∑ j ∈ Finset.range k, Nat.popcountChoose q j := by
  let U := Finset.univ.filter
    (fun c : Subcube (Fin n) ↦ c.dim = q ∧ c.upperVertex ∈ initialBinFinset k n)
  have hfilter : containedSubcubes q (initialBinFinset k n) = U := by
    ext c
    simp [U, verts_subset_initialBinFinset_iff hk]
  rw [containedSubcubeCount_def, hfilter]
  have hfiber : U.card =
      ∑ y ∈ initialBinFinset k n,
        (Finset.univ.filter (fun c : Subcube (Fin n) ↦ c.dim = q ∧ c.upperVertex = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun c : Subcube (Fin n) ↦ c.upperVertex) (t := initialBinFinset k n)
      (fun c hc ↦ (Finset.mem_filter.mp hc).2.2)]
    refine Finset.sum_congr rfl fun y hy ↦ congrArg Finset.card ?_
    ext c
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hy⟩, h.2⟩⟩
  rw [hfiber, initialBinFinset_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    rw [card_subcubes_with_upperVertex, Nat.card_filter_binVec_eq_popcount hj_lt,
      Nat.choose_popcount_eq_popcountChoose]
  · refine (Nat.binVec_injOn n).mono fun j hj ↦ ?_
    simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢
    omega

end ExtremalAndInitialSegment

section ThreeTermDecomposition

private lemma apply_eq_some_of_verts_subset_vertexSlice {ι : Type*} {S : Finset (ι → Bool)}
    {r : ι} {b : Bool} {c : Subcube ι} (hsub : c.verts ⊆ (vertexSlice S r b : Set (ι → Bool))) :
    c r = some b := by
  have hlow : c.lowerVertex r = b := (mem_vertexSlice_iff.mp (hsub (lowerVertex_mem_verts c))).2
  have hup : c.upperVertex r = b := (mem_vertexSlice_iff.mp (hsub (upperVertex_mem_verts c))).2
  cases hcr : c r with
  | none =>
    rw [lowerVertex_apply, hcr] at hlow
    rw [upperVertex_apply, hcr] at hup
    exact absurd (hlow.trans hup.symm) Bool.false_ne_true
  | some b' =>
    rw [lowerVertex_apply, hcr] at hlow
    exact congrArg some hlow

variable {ι : Type*} [Fintype ι]

private lemma filter_containedSubcubes_eq_some (q : ℕ) (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    (containedSubcubes q S).filter (fun c ↦ c r = some b) =
      containedSubcubes q (vertexSlice S r b) := by
  ext c
  simp only [Finset.mem_filter, mem_containedSubcubes_iff]
  constructor
  · rintro ⟨⟨hdim, hsub⟩, hcr⟩
    refine ⟨hdim, fun x hx ↦ mem_vertexSlice_iff.mpr ⟨hsub hx, ?_⟩⟩
    exact mem_verts_iff.mp hx r b hcr
  · rintro ⟨hdim, hsub⟩
    refine ⟨⟨hdim, fun x hx ↦ (mem_vertexSlice_iff.mp (hsub hx)).1⟩,
      apply_eq_some_of_verts_subset_vertexSlice hsub⟩

private lemma card_filter_containedSubcubes_none_le {q : ℕ} (hq : 1 ≤ q)
    (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    ((containedSubcubes q S).filter (fun c ↦ c r = none)).card ≤
      containedSubcubeCount (q - 1) (vertexSlice S r b) := by
  rw [containedSubcubeCount_def]
  refine Finset.card_le_card_of_injOn (fun c ↦ c.facet r b) ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_containedSubcubes_iff] at hc
    rcases hc with ⟨⟨hdim, hsub⟩, hcr⟩
    have hr : r ∈ c.freeSet := by simpa [mem_freeSet_iff] using hcr
    rw [Finset.mem_coe, mem_containedSubcubes_iff]
    dsimp only
    refine ⟨?_, ?_⟩
    · have hfd := IsFiniteDim.dim_facet_of_mem_freeSet (isFiniteDim_of_finite c) hr b
      omega
    · intro x hx
      have hxc : x ∈ c.verts :=
        (le_iff_verts_subset.mp (facet_le_of_mem_freeSet hr b)) hx
      exact mem_vertexSlice_iff.mpr ⟨hsub hxc, mem_verts_iff.mp hx r b (facet_apply_self c r b)⟩
  · intro c₁ hc₁ c₂ hc₂ hfacet
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc₁ hc₂
    refine Subcube.ext fun j ↦ ?_
    by_cases hjr : j = r
    · subst hjr
      exact hc₁.2.trans hc₂.2.symm
    · have h := DFunLike.congr_fun hfacet j
      rwa [facet_apply_of_ne hjr, facet_apply_of_ne hjr] at h

/-- Three-term decomposition of `containedSubcubeCount q S` along coordinate `r` and bit `b`:
for `1 ≤ q`, every $q$-dimensional subcube in `S` lies in `S(r, !b)`, lies in `S(r, b)`, or meets
both slices in a `(q - 1)`-dimensional subcube of `S(r, b)`. -/
theorem containedSubcubeCount_le_three_term {q : ℕ} (hq : 1 ≤ q) (S : Finset (ι → Bool))
    (r : ι) (b : Bool) :
    containedSubcubeCount q S ≤
      containedSubcubeCount q (vertexSlice S r (!b)) +
        containedSubcubeCount q (vertexSlice S r b) +
        containedSubcubeCount (q - 1) (vertexSlice S r b) := by
  classical
  let A := containedSubcubes q S
  let A₁ := A.filter (fun c ↦ c r = some (!b))
  let A₂ := A.filter (fun c ↦ c r = some b)
  let A₃ := A.filter (fun c ↦ c r = none)
  have hunion : A = (A₁ ∪ A₂) ∪ A₃ := by
    ext c
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      cases hcr : c r with
      | none => exact Or.inr ⟨hc, rfl⟩
      | some b' =>
        by_cases hb : b' = b
        · exact Or.inl (Or.inr ⟨hc, congrArg some hb⟩)
        · have hnot : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
          exact Or.inl (Or.inl ⟨hc, congrArg some hnot⟩)
    · rintro ((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
  have hdisj1 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h := (Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2
    cases b <;> simp at h
  have hdisj2 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h₃ := (Finset.mem_filter.mp hc₂).2
    rcases Finset.mem_union.mp hc₁ with hc | hc <;>
      have h := (Finset.mem_filter.mp hc).2 <;> simp [h₃] at h
  have hcardA : A.card = A₁.card + A₂.card + A₃.card := by
    have h := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h
  rw [containedSubcubeCount_def, hcardA]
  have h₁ : A₁.card = containedSubcubeCount q (vertexSlice S r (!b)) := by
    rw [containedSubcubeCount_def, ← filter_containedSubcubes_eq_some]
  have h₂ : A₂.card = containedSubcubeCount q (vertexSlice S r b) := by
    rw [containedSubcubeCount_def, ← filter_containedSubcubes_eq_some]
  rw [h₁, h₂]
  exact Nat.add_le_add_left (card_filter_containedSubcubes_none_le hq S r b) _

/-- Exactness of the three-term decomposition of `containedSubcubeCount q S` along coordinate `r`
with distinguished slice `b`. -/
def IsExactThreeTermDecomp (q : ℕ) (S : Finset (ι → Bool)) (r : ι) (b : Bool) : Prop :=
  containedSubcubeCount q S =
    containedSubcubeCount q (vertexSlice S r (!b)) +
      containedSubcubeCount q (vertexSlice S r b) +
      containedSubcubeCount (q - 1) (vertexSlice S r b)

theorem isExactThreeTermDecomp_def (q : ℕ) (S : Finset (ι → Bool)) (r : ι) (b : Bool) :
    IsExactThreeTermDecomp q S r b =
      (containedSubcubeCount q S =
        containedSubcubeCount q (vertexSlice S r (!b)) +
          containedSubcubeCount q (vertexSlice S r b) +
          containedSubcubeCount (q - 1) (vertexSlice S r b)) := by rfl

@[simp, grind =]
theorem isExactThreeTermDecomp_iff {q : ℕ} {S : Finset (ι → Bool)} {r : ι} {b : Bool} :
    IsExactThreeTermDecomp q S r b ↔
      containedSubcubeCount q S =
        containedSubcubeCount q (vertexSlice S r (!b)) +
          containedSubcubeCount q (vertexSlice S r b) +
          containedSubcubeCount (q - 1) (vertexSlice S r b) := by exact Iff.rfl

private lemma ofBoolVec_fin_two (x : Fin 2 → Bool) :
    Nat.ofBoolVec x = (x 0).toNat + 2 * (x 1).toNat := by
  rw [Nat.ofBoolVec_succ, Nat.ofBoolVec_succ, Nat.ofBoolVec_zero_dim]
  have hs : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
  rw [hs]
  ring

private lemma vertexSlice_initialBinFinset_three_two_false :
    vertexSlice (initialBinFinset 3 2) 1 false = initialBinFinset 2 2 := by
  ext x
  rw [mem_vertexSlice_iff, mem_initialBinFinset_iff_ofBoolVec_lt (by omega),
    mem_initialBinFinset_iff_ofBoolVec_lt (by omega), ofBoolVec_fin_two]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp

private lemma vertexSlice_initialBinFinset_three_two_true :
    vertexSlice (initialBinFinset 3 2) 1 true = {Nat.binVec 2 2} := by
  ext x
  rw [mem_vertexSlice_iff, mem_initialBinFinset_iff_ofBoolVec_lt (by omega),
    Finset.mem_singleton, ofBoolVec_fin_two]
  constructor
  · rintro ⟨hlt, hx1⟩
    rw [hx1] at hlt
    have hx0 : x 0 = false := by
      cases h0 : x 0
      · rfl
      · simp [h0] at hlt
    ext r
    fin_cases r
    · simp [hx0]
    · simp only [Fin.mk_one, hx1, Nat.binVec_apply]
      decide
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [Nat.binVec_apply, Fin.val_zero, Fin.val_one]
      decide
    · simp only [Nat.binVec_apply, Fin.val_one]
      decide

/-- Positive non-vacuity witness on the nontrivial carrier `Fin 2 → Bool`: the initial 3-vertex
segment `initialBinFinset 3 2` satisfies `IsExactThreeTermDecomp 1 _ 1 true`. -/
theorem exists_isExactThreeTermDecomp_fin_two :
    ∃ S : Finset (Fin 2 → Bool),
      (vertexSlice S 1 true).Nonempty ∧
        (vertexSlice S 1 true).card ≤ (vertexSlice S 1 false).card ∧
        IsExactThreeTermDecomp 1 S 1 true := by
  refine ⟨initialBinFinset 3 2, ?_, ?_, ?_⟩
  · rw [vertexSlice_initialBinFinset_three_two_true]
    exact Finset.singleton_nonempty _
  · rw [vertexSlice_initialBinFinset_three_two_true, vertexSlice_initialBinFinset_three_two_false,
      Finset.card_singleton, card_initialBinFinset (by omega)]
    omega
  · rw [isExactThreeTermDecomp_iff, Bool.not_true,
      containedSubcubeCount_initialBinFinset (by omega),
      vertexSlice_initialBinFinset_three_two_false,
      containedSubcubeCount_initialBinFinset (by omega),
      vertexSlice_initialBinFinset_three_two_true,
      containedSubcubeCount_singleton, containedSubcubeCount_singleton]
    have hp2 : (2 : ℕ).popcount = 1 := Nat.popcount_two_pow 1
    simp [Finset.sum_range_succ, Nat.popcount_zero, Nat.popcount_one, hp2]

/-- Negative non-tautology witness on the nontrivial carrier `Fin 2 → Bool`: an antipodal pair
has `0` edges, so its three-term decomposition along coordinate `0` is strict (`0 < 1`). -/
theorem exists_not_isExactThreeTermDecomp_fin_two :
    ∃ S : Finset (Fin 2 → Bool),
      (vertexSlice S 0 true).Nonempty ∧
        (vertexSlice S 0 true).card ≤ (vertexSlice S 0 false).card ∧
        ¬ IsExactThreeTermDecomp 1 S 0 true := by
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  let x₁ : Fin 2 → Bool := fun _ ↦ true
  let S : Finset (Fin 2 → Bool) := {x₀, x₁}
  have hf : vertexSlice S 0 false = {x₀} := by
    ext x
    simp only [S, mem_vertexSlice_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · simp [x₁] at h
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  have ht : vertexSlice S 0 true = {x₁} := by
    ext x
    simp only [S, mem_vertexSlice_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · simp [x₀] at h
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, rfl⟩
  have hS1 : containedSubcubeCount 1 S = 0 := by
    rw [containedSubcubeCount_one_eq_card_edgeFinset_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro e he hall
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (SimpleGraph.hypercubeGraph 2).Adj u v := by
        simpa [SimpleGraph.mem_edgeFinset] using he
      obtain ⟨r, hne, huniq⟩ := SimpleGraph.hypercubeGraph_adj_iff_existsUnique.mp hadj
      have hu : u = x₀ ∨ u = x₁ := by simpa [S] using hall u (Sym2.mem_mk_left u v)
      have hv : v = x₀ ∨ v = x₁ := by simpa [S] using hall v (Sym2.mem_mk_right u v)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne rfl
      · have h0 : (0 : Fin 2) = r := huniq 0 (by simp [x₀, x₁])
        have h1 : (1 : Fin 2) = r := huniq 1 (by simp [x₀, x₁])
        exact absurd (h0.trans h1.symm) (by decide)
      · have h0 : (0 : Fin 2) = r := huniq 0 (by simp [x₀, x₁])
        have h1 : (1 : Fin 2) = r := huniq 1 (by simp [x₀, x₁])
        exact absurd (h0.trans h1.symm) (by decide)
      · exact hne rfl
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [ht]
    exact Finset.singleton_nonempty _
  · rw [hf, ht]
    simp
  · rw [isExactThreeTermDecomp_iff, Bool.not_true, hS1, hf, ht,
      containedSubcubeCount_singleton, containedSubcubeCount_singleton,
      containedSubcubeCount_singleton]
    simp

end ThreeTermDecomposition

end PaperLib.Subcube
