module

public import PaperLib.Combinatorics.Design.AffineBlocking.Defs

/-!
# Line-Free Sets, Progression Avoidance, Hypercubes, and Planar Parallel Blocking

This module develops line-free subsets of vector spaces, complement duality between
`(n - 1)`-blocking sets and line-free sets, nontrivial `k`-term arithmetic progression avoidance
(`r_k(F^n)`) and its equivalence with line-freeness over prime fields `ZMod p` (including the
characteristic-`3` cap-set sum characterization), coordinate-avoiding hypercube lower bounds with
`1`-dimensional sharpness, and the planar parallel-line blocking criterion with its `2q - 1`
cardinality formula.

## Main definitions

- `PaperLib.AffineBlocking.IsLineFree`: subsets of a `K`-vector space containing no affine line.
- `PaperLib.AffineBlocking.maxLineFreeCard`: maximum cardinality of a line-free subset of
  `Fin n → F` over a finite field `F`.
- `PaperLib.AffineBlocking.IsAPFree`: subsets of an additive commutative monoid avoiding
  nontrivial `k`-term arithmetic progressions.
- `PaperLib.AffineBlocking.maxAPFreeCard`: maximum cardinality `r_k(F^n)` of a `k`-AP-free subset
  of `Fin n → F` over a finite field `F`.
- `PaperLib.AffineBlocking.coordAvoidCube`, `PaperLib.AffineBlocking.coordAvoidCubeFinset`:
  coordinate-avoiding hypercubes `{x : Fin n → K | ∀ i, x i ≠ c i}` as a `Set` and `Finset`.

## Main results

- `PaperLib.AffineBlocking.AffineEquiv.isLineFree_image_iff`,
  `PaperLib.AffineBlocking.RingEquiv.maxLineFreeCard_eq`,
  `PaperLib.AffineBlocking.AddEquiv.isAPFree_image_iff`: invariance of line-freeness,
  `maxLineFreeCard`, and `IsAPFree` under affine equivalences, field isomorphisms, and additive
  equivalences.
- `PaperLib.AffineBlocking.isBlockingSet_iff_compl_avoids`,
  `PaperLib.AffineBlocking.isBlockingSet_iff_compl`,
  `PaperLib.AffineBlocking.isBlockingSet_sub_one_iff_isLineFree_compl`,
  `PaperLib.AffineBlocking.affineBlockingNumber_add_maxLineFreeCard`: complement duality between
  `(n - 1)`-blocking sets and line-free sets, and the exact sum identity
  `a_{n - 1}(n, F) + maxLineFreeCard n F = (#F)^n` for `1 ≤ n`.
- `PaperLib.AffineBlocking.exists_isAffineLine_zmod3_eq_iff`,
  `PaperLib.AffineBlocking.isAPFree_three_zmod3_iff`,
  `PaperLib.AffineBlocking.isAPFree_prime_iff_isLineFree`,
  `PaperLib.AffineBlocking.maxAPFreeCard_prime_eq_maxLineFreeCard`,
  `PaperLib.AffineBlocking.affineBlockingNumber_add_maxAPFreeCard`: collinearity in
  `ZMod 3`-modules and equivalence between `p`-AP-freeness and line-freeness over prime fields
  `ZMod p`.
- `PaperLib.AffineBlocking.isLineFree_coordAvoidCube`,
  `PaperLib.AffineBlocking.pow_card_sub_one_le_maxLineFreeCard`,
  `PaperLib.AffineBlocking.pow_pred_le_maxAPFreeCard`,
  `PaperLib.AffineBlocking.maxLineFreeCard_one`,
  `PaperLib.AffineBlocking.maxAPFreeCard_prime_one`: coordinate-avoiding hypercubes of size
  `(#F - 1)^n` and exact `1`-dimensional values.
- `PaperLib.AffineBlocking.IsAffineLine.inter_nonempty_or_parallel`,
  `PaperLib.AffineBlocking.isBlockingSet_one_of_parallel_lines`,
  `PaperLib.AffineBlocking.card_eq_two_mul_card_sub_one_of_unique_parallel_inter`: planar
  parallel-line `1`-blocking criterion and cardinality `2q - 1` under unique intersections with
  parallel lines.

## References

- R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A,
  1977, `doi:10.1016/0097-3165(77)90001-2`.
- A. E. Brouwer and A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory
  Ser. A, 1978, `doi:10.1016/0097-3165(78)90013-4`.
- A. Blokhuis, *On the size of a blocking set in PG(2, p)*, Combinatorica, 1994,
  `doi:10.1007/bf01305953`.
- S. Ball, *Finite Geometry and Combinatorial Applications*, Cambridge Univ. Press, 2015,
  `doi:10.1017/cbo9781316257449`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Univ. Press, 2006,
  `doi:10.1017/cbo9780511755149`.
* Benedek Kovács, *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*,
  arXiv:2605.23437 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace PaperLib.AffineBlocking

/-! ### 1. Line-free sets, complement duality, and extremal line-free cardinalities -/

section LineFree

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (K) in
/-- A subset `S : Set V` of a `K`-vector space `V` is line-free over `K` if it contains no affine
line of `V`. -/
@[expose]
def IsLineFree (S : Set V) : Prop :=
  ∀ L : AffineSubspace K V, IsAffineLine K L → ¬ (L : Set V) ⊆ S

variable (K) in
/-- Definitional unfolding of `PaperLib.AffineBlocking.IsLineFree`. -/
theorem isLineFree_def (S : Set V) :
    IsLineFree K S = (∀ L : AffineSubspace K V, IsAffineLine K L → ¬ (L : Set V) ⊆ S) :=
  rfl

/-- Logical characterization of `PaperLib.AffineBlocking.IsLineFree`. -/
@[grind =]
theorem isLineFree_iff {S : Set V} :
    IsLineFree K S ↔ ∀ L : AffineSubspace K V, IsAffineLine K L → ¬ (L : Set V) ⊆ S :=
  Iff.rfl

/-- A line-free set does not contain any affine line. -/
theorem IsLineFree.not_subset {S : Set V} (hS : IsLineFree K S) {L : AffineSubspace K V}
    (hL : IsAffineLine K L) : ¬ (L : Set V) ⊆ S :=
  hS L hL

/-- Anti-monotonicity of `IsLineFree`: any subset of a line-free set is line-free. -/
theorem IsLineFree.anti {S₁ S₂ : Set V} (hS₂ : IsLineFree K S₂) (hsub : S₁ ⊆ S₂) :
    IsLineFree K S₁ :=
  fun L hL hL₁ ↦ hS₂ L hL (hL₁.trans hsub)

variable (K) in
/-- The empty set is unconditionally line-free. -/
theorem isLineFree_empty : IsLineFree K (∅ : Set V) :=
  fun _ hL hsub ↦ let ⟨_, hx⟩ := hL.nonempty; hsub hx

variable (K) in
/-- Every singleton subset `{x}` is line-free. -/
theorem isLineFree_singleton (x : V) : IsLineFree K ({x} : Set V) := by
  intro L hL hsub
  obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_ne_mem
  have hax : a = x := Set.mem_singleton_iff.mp (hsub ha)
  have hbx : b = x := Set.mem_singleton_iff.mp (hsub hb)
  exact hab (hax.trans hbx.symm)

/-- Preimage of a line-free set under an injective affine map is line-free. -/
theorem IsLineFree.preimage_affineMap {S : Set W} (hS : IsLineFree K S) {f : V →ᵃ[K] W}
    (hf : Function.Injective f) : IsLineFree K (f ⁻¹' S) := by
  intro L hL hsub
  apply hS (L.map f) (hL.map_affineMap hf)
  rw [AffineSubspace.coe_map, Set.image_subset_iff]
  exact hsub

/-- An affine equivalence preserves `IsLineFree` on preimages. -/
theorem AffineEquiv.isLineFree_preimage_iff (e : V ≃ᵃ[K] W) {S : Set W} :
    IsLineFree K (e ⁻¹' S) ↔ IsLineFree K S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_affineMap (f := e.toAffineMap) e.injective⟩
  have hpre : IsLineFree K (e.symm ⁻¹' (e ⁻¹' S)) :=
    h.preimage_affineMap (f := e.symm.toAffineMap) e.symm.injective
  have heq : (e.symm : W → V) ⁻¹' (e ⁻¹' S) = S := by
    ext y
    rw [Set.mem_preimage, Set.mem_preimage, e.apply_symm_apply]
  rwa [heq] at hpre

/-- An affine equivalence preserves `IsLineFree` on images. -/
theorem AffineEquiv.isLineFree_image_iff (e : V ≃ᵃ[K] W) {S : Set V} :
    IsLineFree K (e '' S) ↔ IsLineFree K S := by
  have heq : e '' S = e.symm ⁻¹' S := by
    ext y
    rw [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [heq]
  exact AffineEquiv.isLineFree_preimage_iff e.symm

/-- Translation by a vector `v : V` preserves `IsLineFree`. -/
theorem isLineFree_image_add_right_iff (v : V) {S : Set V} :
    IsLineFree K ((· + v) '' S) ↔ IsLineFree K S := by
  have heq : ((· + v) : V → V) = ⇑(AffineEquiv.constVAdd K V v) := by
    ext x
    simp [add_comm]
  rw [heq]
  exact AffineEquiv.isLineFree_image_iff (AffineEquiv.constVAdd K V v)

end LineFree

section ComplementDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A subset `B : Set V` is a `d`-blocking set if and only if its complement `Bᶜ` contains no
codimension-`d` affine subspace of `V`. -/
theorem isBlockingSet_iff_compl_avoids {d : ℕ} {B : Set V} :
    IsBlockingSet K d B ↔
      ∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L → ¬ (L : Set V) ⊆ Bᶜ := by
  rw [isBlockingSet_iff]
  refine forall_congr' fun L ↦ imp_congr_right fun _ ↦ ?_
  classical
  constructor
  · rintro ⟨x, hxB, hxL⟩ hsub
    exact hsub hxL hxB
  · intro hnot
    rw [Set.subset_def] at hnot
    push Not at hnot
    obtain ⟨x, hxL, hxB⟩ := hnot
    exact ⟨x, Set.notMem_compl_iff.mp hxB, hxL⟩

/-- Complement `Bᶜ` is a `d`-blocking set if and only if `B` contains no codimension-`d` affine
subspace of `V`. -/
theorem isBlockingSet_iff_compl {d : ℕ} {B : Set V} :
    IsBlockingSet K d Bᶜ ↔
      ∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L → ¬ (L : Set V) ⊆ B := by
  rw [isBlockingSet_iff_compl_avoids, compl_compl]

/-- In a finite-dimensional `K`-vector space of positive dimension, `B` is a
`(finrank K V - 1)`-blocking set if and only if `Bᶜ` is line-free. -/
theorem isBlockingSet_sub_one_iff_isLineFree_compl_of_pos (hV : 1 ≤ Module.finrank K V)
    {B : Set V} :
    IsBlockingSet K (Module.finrank K V - 1) B ↔ IsLineFree K Bᶜ := by
  rw [isBlockingSet_iff_compl_avoids, isLineFree_iff]
  exact forall_congr' fun L ↦
    imp_congr_left (isCodimAffineSubspace_sub_one_iff_isAffineLine_of_pos hV)

/-- In a finite-dimensional `K`-vector space of positive dimension, `S` is line-free if and only
if `Sᶜ` is a `(finrank K V - 1)`-blocking set. -/
theorem isLineFree_iff_isBlockingSet_sub_one_compl_of_pos (hV : 1 ≤ Module.finrank K V)
    {S : Set V} :
    IsLineFree K S ↔ IsBlockingSet K (Module.finrank K V - 1) Sᶜ := by
  rw [isBlockingSet_sub_one_iff_isLineFree_compl_of_pos hV, compl_compl]

/-- On `Fin n → K` with `1 ≤ n`, `B` is an `(n - 1)`-blocking set if and only if `Bᶜ` is
line-free. -/
theorem isBlockingSet_sub_one_iff_isLineFree_compl {n : ℕ} (hn : 1 ≤ n) {B : Set (Fin n → K)} :
    IsBlockingSet K (n - 1) B ↔ IsLineFree K Bᶜ := by
  rw [isBlockingSet_iff_compl_avoids, isLineFree_iff]
  exact forall_congr' fun L ↦
    imp_congr_left (isCodimAffineSubspace_sub_one_iff_isAffineLine hn)

/-- On `Fin n → K` with `1 ≤ n`, `S` is line-free if and only if `Sᶜ` is an `(n - 1)`-blocking
set. -/
theorem isLineFree_iff_isBlockingSet_sub_one_compl {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n → K)} :
    IsLineFree K S ↔ IsBlockingSet K (n - 1) Sᶜ := by
  rw [isBlockingSet_sub_one_iff_isLineFree_compl hn, compl_compl]

/-- In a `2`-dimensional `K`-vector space, `B` is a `1`-blocking set if and only if `Bᶜ` is
line-free. -/
theorem isBlockingSet_one_iff_isLineFree_compl_of_finrank_two (hV : Module.finrank K V = 2)
    {B : Set V} :
    IsBlockingSet K 1 B ↔ IsLineFree K Bᶜ := by
  rw [isBlockingSet_iff_compl_avoids, isLineFree_iff]
  exact forall_congr' fun L ↦
    imp_congr_left (isCodimAffineSubspace_one_iff_isAffineLine_of_finrank_two hV)

/-- In a `2`-dimensional `K`-vector space, `S` is line-free if and only if `Sᶜ` is a `1`-blocking
set. -/
theorem isLineFree_iff_isBlockingSet_one_compl_of_finrank_two (hV : Module.finrank K V = 2)
    {S : Set V} :
    IsLineFree K S ↔ IsBlockingSet K 1 Sᶜ := by
  rw [isBlockingSet_one_iff_isLineFree_compl_of_finrank_two hV, compl_compl]

/-- On `Fin 2 → K`, `B` is a `1`-blocking set if and only if `Bᶜ` is line-free. -/
theorem isBlockingSet_one_fin_two_iff_isLineFree_compl {B : Set (Fin 2 → K)} :
    IsBlockingSet K 1 B ↔ IsLineFree K Bᶜ :=
  isBlockingSet_one_iff_isLineFree_compl_of_finrank_two (by simp)

/-- On `K × K`, `B` is a `1`-blocking set if and only if `Bᶜ` is line-free. -/
theorem isBlockingSet_one_prod_iff_isLineFree_compl {B : Set (K × K)} :
    IsBlockingSet K 1 B ↔ IsLineFree K Bᶜ :=
  isBlockingSet_one_iff_isLineFree_compl_of_finrank_two (by simp)

end ComplementDuality

section MaxLineFreeCard

/-- Maximum cardinality of a line-free subset of `Fin n → F` over a finite field `F`. -/
@[expose]
noncomputable def maxLineFreeCard (n : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := ‹Fintype F›
  sSup {k : ℕ | ∃ S : Finset (Fin n → F), IsLineFree F (S : Set (Fin n → F)) ∧ S.card = k}

/-- Definitional unfolding of `PaperLib.AffineBlocking.maxLineFreeCard`. -/
theorem maxLineFreeCard_def (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    maxLineFreeCard n F =
      sSup {k : ℕ | ∃ S : Finset (Fin n → F), IsLineFree F (S : Set (Fin n → F)) ∧ S.card = k} :=
  rfl

private theorem finset_card_le_pow {n : ℕ} {F : Type*} [Fintype F] (S : Finset (Fin n → F)) :
    S.card ≤ Fintype.card F ^ n := by
  simpa using S.card_le_univ

/-- Every finite line-free subset of `Fin n → F` has size at most `maxLineFreeCard n F`. -/
theorem IsLineFree.card_le_maxLineFreeCard {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {S : Finset (Fin n → F)} (hS : IsLineFree F (S : Set (Fin n → F))) :
    S.card ≤ maxLineFreeCard n F :=
  le_csSup ⟨Fintype.card F ^ n, fun _ ⟨T, _, hT⟩ ↦ hT ▸ finset_card_le_pow T⟩ ⟨S, hS, rfl⟩

/-- Existence of an extremal line-free `Finset` achieving `maxLineFreeCard n F`. -/
theorem maxLineFreeCard_spec (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    ∃ S : Finset (Fin n → F),
      IsLineFree F (S : Set (Fin n → F)) ∧ S.card = maxLineFreeCard n F :=
  have hmem :
      maxLineFreeCard n F ∈
        {k : ℕ | ∃ S : Finset (Fin n → F), IsLineFree F (S : Set (Fin n → F)) ∧ S.card = k} :=
    Nat.sSup_mem
      ⟨0, ∅, by rw [Finset.coe_empty]; exact isLineFree_empty F, Finset.card_empty⟩
      ⟨Fintype.card F ^ n, fun _ ⟨T, _, hT⟩ ↦ hT ▸ finset_card_le_pow T⟩
  hmem

/-- `maxLineFreeCard n F ≤ m` iff every finite line-free set in `Fin n → F` has size `≤ m`. -/
theorem maxLineFreeCard_le_iff {n m : ℕ} {F : Type*} [Field F] [Fintype F] :
    maxLineFreeCard n F ≤ m ↔
      ∀ S : Finset (Fin n → F), IsLineFree F (S : Set (Fin n → F)) → S.card ≤ m := by
  refine ⟨fun hm S hS ↦ hS.card_le_maxLineFreeCard.trans hm, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := maxLineFreeCard_spec n F
  exact hcard ▸ h S hS

/-- `m ≤ maxLineFreeCard n F` iff there exists a finite line-free set in `Fin n → F` of size
at least `m`. -/
theorem le_maxLineFreeCard_iff {n m : ℕ} {F : Type*} [Field F] [Fintype F] :
    m ≤ maxLineFreeCard n F ↔
      ∃ S : Finset (Fin n → F), IsLineFree F (S : Set (Fin n → F)) ∧ m ≤ S.card := by
  refine ⟨fun hm ↦ ?_, fun ⟨S, hS, hm⟩ ↦ hm.trans hS.card_le_maxLineFreeCard⟩
  obtain ⟨S, hS, hcard⟩ := maxLineFreeCard_spec n F
  exact ⟨S, hS, hcard ▸ hm⟩

/-- In dimension `0`, the unique point of `Fin 0 → F` forms a line-free set of size `1`. -/
@[simp]
theorem maxLineFreeCard_zero (F : Type*) [Field F] [Fintype F] :
    maxLineFreeCard 0 F = 1 := by
  apply le_antisymm
  · rw [maxLineFreeCard_le_iff]
    intro S _
    simpa using finset_card_le_pow S
  · rw [le_maxLineFreeCard_iff]
    refine ⟨Finset.univ, ?_, by simp⟩
    rw [Finset.coe_univ, isLineFree_iff]
    intro L hL _
    obtain ⟨x, _, y, _, hxy⟩ := hL.exists_ne_mem
    exact hxy (Subsingleton.elim x y)

/-- Complement duality identity (`1 ≤ n`): the `(n - 1)`-blocking number and the maximum line-free
cardinality of `Fin n → F` sum to `(#F)^n`. -/
theorem affineBlockingNumber_add_maxLineFreeCard {n : ℕ} (hn : 1 ≤ n) (F : Type*)
    [Field F] [Fintype F] :
    affineBlockingNumber (n - 1) n F + maxLineFreeCard n F = Fintype.card F ^ n := by
  classical
  have hcard_univ : Fintype.card (Fin n → F) = Fintype.card F ^ n := by simp
  apply le_antisymm
  · obtain ⟨S, hS, hScard⟩ := maxLineFreeCard_spec n F
    have hB : IsBlockingSet F (n - 1) ((Sᶜ : Finset (Fin n → F)) : Set (Fin n → F)) := by
      rw [Finset.coe_compl]
      exact (isLineFree_iff_isBlockingSet_sub_one_compl hn).mp hS
    have hle := hB.affineBlockingNumber_le
    have hsum : (Sᶜ : Finset (Fin n → F)).card + S.card = Fintype.card F ^ n := by
      rw [Finset.card_compl, hcard_univ, Nat.sub_add_cancel (finset_card_le_pow S)]
    omega
  · obtain ⟨B, hB, hBcard⟩ := affineBlockingNumber_spec (n - 1) n F
    have hS : IsLineFree F ((Bᶜ : Finset (Fin n → F)) : Set (Fin n → F)) := by
      rw [Finset.coe_compl]
      exact (isBlockingSet_sub_one_iff_isLineFree_compl hn).mp hB
    have hle := hS.card_le_maxLineFreeCard
    have hsum : B.card + (Bᶜ : Finset (Fin n → F)).card = Fintype.card F ^ n := by
      rw [Finset.card_compl, hcard_univ, Nat.add_sub_cancel' (finset_card_le_pow B)]
    omega

/-- Field isomorphism invariance of `PaperLib.AffineBlocking.maxLineFreeCard`: isomorphic finite
fields have equal maximum line-free cardinalities in every dimension `n`. -/
theorem RingEquiv.maxLineFreeCard_eq {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (n : ℕ) :
    maxLineFreeCard n F₁ = maxLineFreeCard n F₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := affineBlockingNumber_add_maxLineFreeCard hn F₁
    have h2 := affineBlockingNumber_add_maxLineFreeCard hn F₂
    have he := RingEquiv.affineBlockingNumber_eq e (n - 1) n
    have hc : Fintype.card F₁ = Fintype.card F₂ := Fintype.card_congr e.toEquiv
    rw [hc, he] at h1
    omega

end MaxLineFreeCard

/-! ### 2. Nontrivial `k`-term progression avoidance and prime-field equivalence -/

section APFree

variable {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]

/-- A subset `S : Set V` of an additive commutative monoid is `k`-AP-free if it contains no
nontrivial `k`-term arithmetic progression `a, a + d, ..., a + (k - 1) • d` with `d ≠ 0`. -/
@[expose]
def IsAPFree (k : ℕ) (S : Set V) : Prop :=
  ∀ a d : V, d ≠ 0 → ¬ (∀ i : Fin k, a + (i : ℕ) • d ∈ S)

/-- Definitional unfolding of `PaperLib.AffineBlocking.IsAPFree`. -/
theorem isAPFree_def (k : ℕ) (S : Set V) :
    IsAPFree k S = (∀ a d : V, d ≠ 0 → ¬ (∀ i : Fin k, a + (i : ℕ) • d ∈ S)) :=
  rfl

/-- Logical characterization of `PaperLib.AffineBlocking.IsAPFree`. -/
@[grind =]
theorem isAPFree_iff {k : ℕ} {S : Set V} :
    IsAPFree k S ↔ ∀ a d : V, d ≠ 0 → ¬ (∀ i : Fin k, a + (i : ℕ) • d ∈ S) :=
  Iff.rfl

/-- Anti-monotonicity of `IsAPFree`: any subset of a `k`-AP-free set is `k`-AP-free. -/
theorem IsAPFree.anti {k : ℕ} {S₁ S₂ : Set V} (hS₂ : IsAPFree k S₂) (hsub : S₁ ⊆ S₂) :
    IsAPFree k S₁ :=
  fun a d hd hap ↦ hS₂ a d hd fun i ↦ hsub (hap i)

/-- For `1 ≤ k`, the empty set is `k`-AP-free. -/
theorem isAPFree_empty {k : ℕ} (hk : 1 ≤ k) : IsAPFree k (∅ : Set V) :=
  fun _ _ _ hap ↦ hap ⟨0, hk⟩

/-- Preimage of a `k`-AP-free set under an injective additive monoid homomorphism is
`k`-AP-free. -/
theorem IsAPFree.preimage_addMonoidHom {k : ℕ} {S : Set W} (hS : IsAPFree k S) {f : V →+ W}
    (hf : Function.Injective f) : IsAPFree k (f ⁻¹' S) := by
  intro a d hd hap
  have hfd : f d ≠ 0 := fun h0 ↦ hd (hf (by rw [h0, map_zero]))
  apply hS (f a) (f d) hfd
  intro i
  have hi := hap i
  simpa [map_add, map_nsmul] using hi

/-- An additive equivalence preserves `IsAPFree` on images. -/
theorem AddEquiv.isAPFree_image_iff (e : V ≃+ W) {k : ℕ} {S : Set V} :
    IsAPFree k (e '' S) ↔ IsAPFree k S := by
  constructor
  · intro h
    have hpre : IsAPFree k (e ⁻¹' (e '' S)) :=
      h.preimage_addMonoidHom (f := e.toAddMonoidHom) e.injective
    rwa [Set.preimage_image_eq S e.injective] at hpre
  · intro h
    have hpre : IsAPFree k (e.symm ⁻¹' S) :=
      h.preimage_addMonoidHom (f := e.symm.toAddMonoidHom) e.symm.injective
    have heq : (e.symm : W → V) ⁻¹' S = e '' S := by
      ext y
      rw [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx⟩
    rwa [heq] at hpre

end APFree

section MaxAPFreeCard

/-- Maximum cardinality `r_k(F^n)` of a `k`-AP-free subset of `Fin n → F` over a finite field
`F`. -/
@[expose]
noncomputable def maxAPFreeCard (k n : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := ‹Field F›
  let _ := ‹Fintype F›
  sSup {m : ℕ | ∃ S : Finset (Fin n → F), IsAPFree k (S : Set (Fin n → F)) ∧ S.card = m}

/-- Definitional unfolding of `PaperLib.AffineBlocking.maxAPFreeCard`. -/
theorem maxAPFreeCard_def (k n : ℕ) (F : Type*) [Field F] [Fintype F] :
    maxAPFreeCard k n F =
      sSup {m : ℕ | ∃ S : Finset (Fin n → F), IsAPFree k (S : Set (Fin n → F)) ∧ S.card = m} :=
  rfl

/-- Every finite `k`-AP-free subset of `Fin n → F` has size at most `maxAPFreeCard k n F`. -/
theorem IsAPFree.card_le_maxAPFreeCard {k n : ℕ} {F : Type*} [Field F] [Fintype F]
    {S : Finset (Fin n → F)} (hS : IsAPFree k (S : Set (Fin n → F))) :
    S.card ≤ maxAPFreeCard k n F :=
  le_csSup ⟨Fintype.card F ^ n, fun _ ⟨T, _, hT⟩ ↦ hT ▸ finset_card_le_pow T⟩ ⟨S, hS, rfl⟩

/-- For `1 ≤ k`, there exists an extremal `k`-AP-free `Finset` achieving `maxAPFreeCard k n F`. -/
theorem maxAPFreeCard_spec {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    ∃ S : Finset (Fin n → F),
      IsAPFree k (S : Set (Fin n → F)) ∧ S.card = maxAPFreeCard k n F :=
  have hmem :
      maxAPFreeCard k n F ∈
        {m : ℕ | ∃ S : Finset (Fin n → F), IsAPFree k (S : Set (Fin n → F)) ∧ S.card = m} :=
    Nat.sSup_mem
      ⟨0, ∅, by rw [Finset.coe_empty]; exact isAPFree_empty hk, Finset.card_empty⟩
      ⟨Fintype.card F ^ n, fun _ ⟨T, _, hT⟩ ↦ hT ▸ finset_card_le_pow T⟩
  hmem

/-- `maxAPFreeCard k n F ≤ m` iff every finite `k`-AP-free set in `Fin n → F` has size `≤ m`. -/
theorem maxAPFreeCard_le_iff {k n m : ℕ} {F : Type*} [Field F] [Fintype F] :
    maxAPFreeCard k n F ≤ m ↔
      ∀ S : Finset (Fin n → F), IsAPFree k (S : Set (Fin n → F)) → S.card ≤ m := by
  refine ⟨fun hm S hS ↦ hS.card_le_maxAPFreeCard.trans hm, fun h ↦ ?_⟩
  let s := {m' : ℕ | ∃ S : Finset (Fin n → F), IsAPFree k (S : Set (Fin n → F)) ∧ S.card = m'}
  by_cases hne : s.Nonempty
  · have hmem : maxAPFreeCard k n F ∈ s :=
      Nat.sSup_mem hne ⟨Fintype.card F ^ n, fun _ ⟨T, _, hT⟩ ↦ hT ▸ finset_card_le_pow T⟩
    obtain ⟨S, hS, hcard⟩ := hmem
    exact hcard ▸ h S hS
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [maxAPFreeCard_def]
    change sSup s ≤ m
    rw [hne, sSup_empty]
    exact Nat.zero_le m

/-- For `1 ≤ k`, `m ≤ maxAPFreeCard k n F` iff there exists a finite `k`-AP-free set in
`Fin n → F` of size at least `m`. -/
theorem le_maxAPFreeCard_iff {k n m : ℕ} (hk : 1 ≤ k) {F : Type*} [Field F] [Fintype F] :
    m ≤ maxAPFreeCard k n F ↔
      ∃ S : Finset (Fin n → F), IsAPFree k (S : Set (Fin n → F)) ∧ m ≤ S.card := by
  refine ⟨fun hm ↦ ?_, fun ⟨S, hS, hm⟩ ↦ hm.trans hS.card_le_maxAPFreeCard⟩
  obtain ⟨S, hS, hcard⟩ := maxAPFreeCard_spec hk n F
  exact ⟨S, hS, hcard ▸ hm⟩

end MaxAPFreeCard

section PrimeAndZMod3

/-- Over `ZMod p` (`p` prime), `affineLineParam (ZMod p) a d` is contained in `S` if and only if
all `p` progression terms `a + (i : ℕ) • d` (`i : Fin p`) belong to `S`. -/
theorem affineLineParam_zmod_subset_iff {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {a d : V} {S : Set V} :
    (affineLineParam (ZMod p) a d : Set V) ⊆ S ↔ ∀ i : Fin p, a + (i : ℕ) • d ∈ S := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have _ : NeZero p := ⟨hp_pos.ne'⟩
  constructor
  · intro hsub i
    apply hsub
    have hmem := add_smul_mem_affineLineParam a d ((i : ℕ) : ZMod p)
    rwa [Nat.cast_smul_eq_nsmul (ZMod p) (i : ℕ) d] at hmem
  · intro hap x hx
    rw [SetLike.mem_coe, mem_affineLineParam_iff] at hx
    obtain ⟨t, rfl⟩ := hx
    let i : Fin p := ⟨t.val, t.val_lt⟩
    have ht : t = ((i : ℕ) : ZMod p) := (ZMod.natCast_zmod_val t).symm
    rw [ht, Nat.cast_smul_eq_nsmul (ZMod p) (i : ℕ) d]
    exact hap i

/-- Over a prime field `ZMod p`, `p`-AP-freeness is equivalent to line-freeness. -/
theorem isAPFree_prime_iff_isLineFree {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {S : Set V} :
    IsAPFree p S ↔ IsLineFree (ZMod p) S := by
  rw [isAPFree_iff, isLineFree_iff]
  constructor
  · intro hap L hL hsub
    obtain ⟨a, d, hd, rfl⟩ := hL.exists_eq_affineLineParam
    exact hap a d hd (affineLineParam_zmod_subset_iff.mp hsub)
  · intro hlf a d hd hap
    exact hlf (affineLineParam (ZMod p) a d) (isAffineLine_affineLineParam hd)
      (affineLineParam_zmod_subset_iff.mpr hap)

private theorem zmod3_three_nsmul_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (v : V) : (3 : ℕ) • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3 v]
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h3, zero_smul]

/-- Point-set description of `affineLineParam (ZMod 3) a d` as the three-element set
`{a, a + d, a + (2 : ZMod 3) • d}`. -/
theorem coe_affineLineParam_zmod3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] (a d : V) :
    (affineLineParam (ZMod 3) a d : Set V) = {a, a + d, a + (2 : ZMod 3) • d} := by
  ext x
  rw [SetLike.mem_coe, mem_affineLineParam_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by revert t; decide
    rcases ht with rfl | rfl | rfl
    · left; simp
    · right; left; simp
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, rfl⟩

/-- Collinearity criterion in a `ZMod 3`-module: for distinct `a ≠ b`, the set `{a, b, c}` is the
point set of an affine line over `ZMod 3` if and only if `a + b + c = 0`. -/
theorem exists_isAffineLine_zmod3_eq_iff {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {a b c : V} (hab : a ≠ b) :
    (∃ L : AffineSubspace (ZMod 3) V, IsAffineLine (ZMod 3) L ∧ (L : Set V) = {a, b, c}) ↔
      a + b + c = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · rintro ⟨L, hL, hset⟩
    obtain ⟨p, v, hv, rfl⟩ := hL.exists_eq_affineLineParam
    rw [coe_affineLineParam_zmod3] at hset
    let p₀ : V := p
    let p₁ : V := p + v
    let p₂ : V := p + (2 : ZMod 3) • v
    have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁, hv]
    have hp02 : p₀ ≠ p₂ := fun heq ↦ by
      have hsub : (2 : ZMod 3) • v = 0 := add_left_cancel (heq.symm.trans (add_zero p).symm)
      have h2 : (2 : ZMod 3) ≠ 0 := fun h ↦ by cases h
      exact hv ((smul_eq_zero.mp hsub).resolve_left h2)
    have hp12 : p₁ ≠ p₂ := fun heq ↦ by
      have hsub : ((2 : ZMod 3) - 1) • v = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact add_left_cancel heq.symm
      have h21 : (2 : ZMod 3) - 1 = 1 := rfl
      rw [h21, one_smul] at hsub
      exact hv hsub
    have hsum_p : p₀ + p₁ + p₂ = 0 := by
      have h2 : (2 : ZMod 3) • v = (2 : ℕ) • v := by
        simpa using Nat.cast_smul_eq_nsmul (ZMod 3) 2 v
      calc
        p₀ + p₁ + p₂ = (3 : ℕ) • p + (3 : ℕ) • v := by simp only [p₀, p₁, p₂, h2]; abel
        _ = 0 := by rw [zmod3_three_nsmul_eq_zero, zmod3_three_nsmul_eq_zero, add_zero]
    have hp_mem : ∀ u, u ∈ ({p₀, p₁, p₂} : Set V) ↔ u ∈ ({a, b, c} : Set V) := fun u ↦ by
      change u ∈ ({p, p + v, p + (2 : ZMod 3) • v} : Set V) ↔ u ∈ ({a, b, c} : Set V)
      rw [hset]
    have h0 : p₀ = a ∨ p₀ = b ∨ p₀ = c := by simpa using (hp_mem p₀).mp (by simp)
    have h1 : p₁ = a ∨ p₁ = b ∨ p₁ = c := by simpa using (hp_mem p₁).mp (by simp)
    have h2' : p₂ = a ∨ p₂ = b ∨ p₂ = c := by simpa using (hp_mem p₂).mp (by simp)
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2' with h2' | h2' | h2'
    all_goals
      first
      | exact absurd (h0.trans h1.symm) hp01
      | exact absurd (h0.trans h2'.symm) hp02
      | exact absurd (h1.trans h2'.symm) hp12
      | (rw [← hsum_p, h0, h1, h2']; done)
      | (rw [← hsum_p, h0, h1, h2']; abel)
  · intro hsum
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨affineLineParam (ZMod 3) a (b - a), isAffineLine_affineLineParam hd, ?_⟩
    rw [coe_affineLineParam_zmod3]
    have hb_eq : a + (b - a) = b := add_sub_cancel a b
    have hc_eq : a + (2 : ZMod 3) • (b - a) = c := by
      have h2 : (2 : ZMod 3) • (b - a) = (2 : ℕ) • (b - a) := by
        simpa using Nat.cast_smul_eq_nsmul (ZMod 3) 2 (b - a)
      refine add_right_cancel (b := a + b) ?_
      calc
        (a + (2 : ZMod 3) • (b - a)) + (a + b) = (3 : ℕ) • b := by rw [h2]; abel
        _ = 0 := zmod3_three_nsmul_eq_zero b
        _ = c + (a + b) := by rw [← hsum]; abel
    rw [hb_eq, hc_eq]

/-- Over a `ZMod 3`-module, `S` is `3`-AP-free if and only if no three points `a, b, c ∈ S` with
`a ≠ b` satisfy `a + b + c = 0`. -/
theorem isAPFree_three_zmod3_iff {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] {S : Set V} :
    IsAPFree 3 S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a + b + c ≠ 0 := by
  rw [isAPFree_iff]
  constructor
  · intro hap a ha b hb c hc hab hsum
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    apply hap a (b - a) hd
    intro i
    fin_cases i
    · simpa using ha
    · simpa [add_sub_cancel] using hb
    · have hc_eq : a + (2 : ℕ) • (b - a) = c := by
        have hadd : (a + (2 : ℕ) • (b - a)) + (a + b) = c + (a + b) := by
          calc
            (a + (2 : ℕ) • (b - a)) + (a + b) = (3 : ℕ) • b := by abel
            _ = 0 := zmod3_three_nsmul_eq_zero b
            _ = a + b + c := hsum.symm
            _ = c + (a + b) := by abel
        exact add_right_cancel hadd
      change a + (2 : ℕ) • (b - a) ∈ S
      rwa [hc_eq]
  · intro h a d hd hap
    have h0 : a ∈ S := by simpa using hap 0
    have h1 : a + d ∈ S := by simpa using hap 1
    have h2 : a + (2 : ℕ) • d ∈ S := hap 2
    have hne : a ≠ a + d := by simp [hd]
    apply h a h0 (a + d) h1 (a + (2 : ℕ) • d) h2 hne
    calc
      a + (a + d) + (a + (2 : ℕ) • d) = (3 : ℕ) • a + (3 : ℕ) • d := by abel
      _ = 0 := by rw [zmod3_three_nsmul_eq_zero, zmod3_three_nsmul_eq_zero, add_zero]

/-- Over a `ZMod 3`-module, `S` is line-free if and only if no three points `a, b, c ∈ S` with
`a ≠ b` satisfy `a + b + c = 0`. -/
theorem isLineFree_zmod3_iff {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] {S : Set V} :
    IsLineFree (ZMod 3) S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a + b + c ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← isAPFree_prime_iff_isLineFree, isAPFree_three_zmod3_iff]

/-- Over a prime field `ZMod p`, `maxAPFreeCard p n (ZMod p)` equals
`maxLineFreeCard n (ZMod p)`. -/
theorem maxAPFreeCard_prime_eq_maxLineFreeCard (p n : ℕ) [Fact p.Prime] :
    maxAPFreeCard p n (ZMod p) = maxLineFreeCard n (ZMod p) := by
  rw [maxAPFreeCard_def, maxLineFreeCard_def]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun S ↦ and_congr_left' isAPFree_prime_iff_isLineFree

/-- Over a prime field `ZMod p` with `1 ≤ n`, the `(n - 1)`-blocking number and `r_p((ZMod p)^n)`
sum to `p^n`. -/
theorem affineBlockingNumber_add_maxAPFreeCard {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    affineBlockingNumber (n - 1) n (ZMod p) + maxAPFreeCard p n (ZMod p) = p ^ n := by
  rw [maxAPFreeCard_prime_eq_maxLineFreeCard, affineBlockingNumber_add_maxLineFreeCard hn (ZMod p),
    ZMod.card]

end PrimeAndZMod3

/-! ### 3. Coordinate-avoiding hypercubes and `1`-dimensional sharpness -/

section CoordAvoidCube

/-- The coordinate-avoiding hypercube `{x : Fin n → K | ∀ i, x i ≠ c i}` avoiding `c i` in each
coordinate `i`. -/
@[expose]
def coordAvoidCube {n : ℕ} {K : Type*} (c : Fin n → K) : Set (Fin n → K) :=
  {x : Fin n → K | ∀ i : Fin n, x i ≠ c i}

/-- Definitional unfolding of `PaperLib.AffineBlocking.coordAvoidCube`. -/
theorem coordAvoidCube_def {n : ℕ} {K : Type*} (c : Fin n → K) :
    coordAvoidCube c = {x : Fin n → K | ∀ i : Fin n, x i ≠ c i} :=
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.coordAvoidCube`. -/
@[grind =]
theorem mem_coordAvoidCube_iff {n : ℕ} {K : Type*} {c x : Fin n → K} :
    x ∈ coordAvoidCube c ↔ ∀ i : Fin n, x i ≠ c i :=
  Iff.rfl

/-- Finite coordinate-avoiding hypercube in `Fin n → F` as a `Finset`. -/
@[expose]
noncomputable def coordAvoidCubeFinset {n : ℕ} {F : Type*} [Fintype F] (c : Fin n → F) :
    Finset (Fin n → F) := by
  classical
  exact Fintype.piFinset fun i ↦ Finset.univ.erase (c i)

/-- Definitional unfolding of `PaperLib.AffineBlocking.coordAvoidCubeFinset`. -/
theorem coordAvoidCubeFinset_def {n : ℕ} {F : Type*} [Fintype F] (c : Fin n → F) :
    coordAvoidCubeFinset c =
      (by classical exact Fintype.piFinset fun i ↦ Finset.univ.erase (c i)) :=
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.coordAvoidCubeFinset`. -/
@[grind =]
theorem mem_coordAvoidCubeFinset_iff {n : ℕ} {F : Type*} [Fintype F] {c x : Fin n → F} :
    x ∈ coordAvoidCubeFinset c ↔ ∀ i : Fin n, x i ≠ c i := by
  classical
  simp [coordAvoidCubeFinset_def]

/-- Coercion of `coordAvoidCubeFinset c` to `Set (Fin n → F)` equals `coordAvoidCube c`. -/
@[simp]
theorem coe_coordAvoidCubeFinset {n : ℕ} {F : Type*} [Fintype F] (c : Fin n → F) :
    (coordAvoidCubeFinset c : Set (Fin n → F)) = coordAvoidCube c := by
  ext x
  rw [Finset.mem_coe, mem_coordAvoidCubeFinset_iff, mem_coordAvoidCube_iff]

/-- Cardinality of `coordAvoidCubeFinset c` is `(#F - 1)^n`. -/
@[simp]
theorem card_coordAvoidCubeFinset {n : ℕ} {F : Type*} [Fintype F] (c : Fin n → F) :
    (coordAvoidCubeFinset c).card = (Fintype.card F - 1) ^ n := by
  classical
  rw [coordAvoidCubeFinset_def, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _)]

/-- Every coordinate-avoiding hypercube `coordAvoidCube c` in `Fin n → K` is line-free. -/
theorem isLineFree_coordAvoidCube {n : ℕ} {K : Type*} [Field K] (c : Fin n → K) :
    IsLineFree K (coordAvoidCube c) := by
  rw [isLineFree_iff]
  intro L hL hsub
  obtain ⟨a, v, hv, rfl⟩ := hL.exists_eq_affineLineParam
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
  let t : K := (c i - a i) / v i
  have hmem : a + t • v ∈ coordAvoidCube c := hsub (add_smul_mem_affineLineParam a v t)
  rw [mem_coordAvoidCube_iff] at hmem
  apply hmem i
  simp [t, div_mul_cancel₀ _ hvi]

/-- Hypercube lower bound: `(#F - 1)^n ≤ maxLineFreeCard n F`. -/
theorem pow_card_sub_one_le_maxLineFreeCard (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F - 1) ^ n ≤ maxLineFreeCard n F := by
  have hlf : IsLineFree F ((coordAvoidCubeFinset (0 : Fin n → F)) : Set (Fin n → F)) := by
    rw [coe_coordAvoidCubeFinset]
    exact isLineFree_coordAvoidCube 0
  simpa using hlf.card_le_maxLineFreeCard

/-- Hypercube lower bound over prime fields: `(p - 1)^n ≤ maxAPFreeCard p n (ZMod p)`. -/
theorem pow_pred_le_maxAPFreeCard (p n : ℕ) [Fact p.Prime] :
    (p - 1) ^ n ≤ maxAPFreeCard p n (ZMod p) := by
  rw [maxAPFreeCard_prime_eq_maxLineFreeCard]
  simpa [ZMod.card] using pow_card_sub_one_le_maxLineFreeCard n (ZMod p)

/-- Upper bound on `(n - 1)`-blocking numbers (`1 ≤ n`) from the coordinate-avoiding hypercube:
`a_{n - 1}(n, F) ≤ (#F)^n - (#F - 1)^n`. -/
theorem affineBlockingNumber_sub_one_le {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber (n - 1) n F ≤ Fintype.card F ^ n - (Fintype.card F - 1) ^ n := by
  have hsum := affineBlockingNumber_add_maxLineFreeCard hn F
  have hlow := pow_card_sub_one_le_maxLineFreeCard n F
  omega

/-- Exact `1`-dimensional line-free cardinality: `maxLineFreeCard 1 F = #F - 1`. -/
@[simp]
theorem maxLineFreeCard_one (F : Type*) [Field F] [Fintype F] :
    maxLineFreeCard 1 F = Fintype.card F - 1 := by
  apply le_antisymm
  · rw [maxLineFreeCard_le_iff]
    intro S hS
    have hcard_le : S.card ≤ Fintype.card F := by simpa using finset_card_le_pow S
    have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
    by_contra hlt
    have heq_card : S.card = Fintype.card (Fin 1 → F) := by
      simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
      omega
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S heq_card
    have hv : (fun _ : Fin 1 ↦ (1 : F)) ≠ 0 := by
      intro h0
      have h10 : (1 : F) = 0 := congrFun h0 0
      exact one_ne_zero h10
    have hline : IsAffineLine F (affineLineParam F (0 : Fin 1 → F) (fun _ ↦ 1)) :=
      isAffineLine_affineLineParam hv
    apply hS _ hline
    rw [hSu, Finset.coe_univ]
    exact Set.subset_univ _
  · simpa using pow_card_sub_one_le_maxLineFreeCard 1 F

/-- Exact `1`-dimensional `p`-AP-free cardinality over `ZMod p`:
`maxAPFreeCard p 1 (ZMod p) = p - 1`. -/
@[simp]
theorem maxAPFreeCard_prime_one (p : ℕ) [Fact p.Prime] :
    maxAPFreeCard p 1 (ZMod p) = p - 1 := by
  rw [maxAPFreeCard_prime_eq_maxLineFreeCard, maxLineFreeCard_one, ZMod.card]

end CoordAvoidCube

/-! ### 4. Planar parallel-line blocking criterion and `2q - 1` cardinality -/

section PlanarParallelBlocking

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In a `2`-dimensional `K`-vector space, any two affine lines either intersect or have the same
direction submodule. -/
theorem IsAffineLine.inter_nonempty_or_direction_eq {L₁ L₂ : AffineSubspace K V}
    (h₁ : IsAffineLine K L₁) (h₂ : IsAffineLine K L₂) (hV : Module.finrank K V = 2) :
    ((L₁ : Set V) ∩ (L₂ : Set V)).Nonempty ∨ L₁.direction = L₂.direction := by
  by_cases hdir : L₁.direction = L₂.direction
  · exact Or.inr hdir
  · refine Or.inl ?_
    have hinf_lt : Module.finrank K ↥(L₁.direction ⊓ L₂.direction) = 0 := by
      have hle : Module.finrank K ↥(L₁.direction ⊓ L₂.direction) ≤ 1 := by
        rw [← h₁.finrank_direction]
        exact Submodule.finrank_mono inf_le_left
      by_contra hne0
      have heq1 : Module.finrank K ↥(L₁.direction ⊓ L₂.direction) = 1 := by omega
      have h1 : L₁.direction ⊓ L₂.direction = L₁.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans h₁.finrank_direction.symm)
      have h2 : L₁.direction ⊓ L₂.direction = L₂.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans h₂.finrank_direction.symm)
      exact hdir (h1.symm.trans h2)
    have hsup_dim : Module.finrank K ↥(L₁.direction ⊔ L₂.direction) = Module.finrank K V := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L₁.direction L₂.direction
      rw [hinf_lt, h₁.finrank_direction, h₂.finrank_direction] at hgrass
      rw [hV]
      omega
    have hsup_top : L₁.direction ⊔ L₂.direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq hsup_dim
    obtain ⟨p₁, hp₁⟩ := h₁.nonempty
    obtain ⟨p₂, hp₂⟩ := h₂.nonempty
    have hmem_sup : p₂ - p₁ ∈ L₁.direction ⊔ L₂.direction := by
      rw [hsup_top]
      exact Submodule.mem_top
    rw [Submodule.mem_sup] at hmem_sup
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := hmem_sup
    refine ⟨u₁ + p₁, ?_, ?_⟩
    · exact AffineSubspace.vadd_mem_of_mem_direction hu₁ hp₁
    · have hx2 : u₁ + p₁ = -u₂ + p₂ := by
        calc
          u₁ + p₁ = u₁ + u₂ + p₁ - u₂ := by abel
          _ = p₂ - p₁ + p₁ - u₂ := by rw [hu_eq]
          _ = -u₂ + p₂ := by abel
      rw [hx2]
      exact AffineSubspace.vadd_mem_of_mem_direction (L₂.direction.neg_mem hu₂) hp₂

/-- In a `2`-dimensional `K`-vector space, any two affine lines either intersect or are
parallel. -/
theorem IsAffineLine.inter_nonempty_or_parallel {L₁ L₂ : AffineSubspace K V}
    (h₁ : IsAffineLine K L₁) (h₂ : IsAffineLine K L₂) (hV : Module.finrank K V = 2) :
    ((L₁ : Set V) ∩ (L₂ : Set V)).Nonempty ∨ L₁ ∥ L₂ := by
  rw [h₁.parallel_iff_direction_eq h₂]
  exact h₁.inter_nonempty_or_direction_eq h₂ hV

/-- Planar parallel-line blocking criterion: in a `2`-dimensional `K`-vector space, if `B`
contains an affine line `L` and meets every affine line parallel to `L`, then `B` is a
`1`-blocking set. -/
theorem isBlockingSet_one_of_parallel_lines (hV : Module.finrank K V = 2) {B : Set V}
    {L : AffineSubspace K V} (hL : IsAffineLine K L) (hLB : (L : Set V) ⊆ B)
    (hpar : ∀ L' : AffineSubspace K V, IsAffineLine K L' → L' ∥ L → ∃ x ∈ B, x ∈ L') :
    IsBlockingSet K 1 B := by
  rw [isBlockingSet_iff]
  intro L' hL'
  have hL'line : IsAffineLine K L' :=
    (isCodimAffineSubspace_one_iff_isAffineLine_of_finrank_two hV).mp hL'
  rcases hL'line.inter_nonempty_or_parallel hL hV with ⟨x, hxL', hxL⟩ | hparallel
  · exact ⟨x, hLB hxL, hxL'⟩
  · exact hpar L' hL'line hparallel

/-- Planar parallel-line blocking criterion on `Fin 2 → K`. -/
theorem isBlockingSet_one_fin_two_of_parallel_lines {B : Set (Fin 2 → K)}
    {L : AffineSubspace K (Fin 2 → K)} (hL : IsAffineLine K L)
    (hLB : (L : Set (Fin 2 → K)) ⊆ B)
    (hpar : ∀ L' : AffineSubspace K (Fin 2 → K), IsAffineLine K L' → L' ∥ L → ∃ x ∈ B, x ∈ L') :
    IsBlockingSet K 1 B :=
  isBlockingSet_one_of_parallel_lines (by simp) hL hLB hpar

/-- Planar parallel-line blocking criterion on `K × K`. -/
theorem isBlockingSet_one_prod_of_parallel_lines {B : Set (K × K)}
    {L : AffineSubspace K (K × K)} (hL : IsAffineLine K L) (hLB : (L : Set (K × K)) ⊆ B)
    (hpar : ∀ L' : AffineSubspace K (K × K), IsAffineLine K L' → L' ∥ L → ∃ x ∈ B, x ∈ L') :
    IsBlockingSet K 1 B :=
  isBlockingSet_one_of_parallel_lines (by simp) hL hLB hpar

end PlanarParallelBlocking

section PlanarBlockingCard

/-- Over a finite field `F`, every affine line `L` in a `F`-vector space `V` is the underlying
set of a `Finset V` of cardinality `Fintype.card F`. -/
theorem IsAffineLine.exists_finset_coe_eq {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] {L : AffineSubspace F V} (hL : IsAffineLine F L) :
    ∃ T : Finset V, (T : Set V) = (L : Set V) ∧ T.card = Fintype.card F := by
  classical
  obtain ⟨a, v, hv, rfl⟩ := hL.exists_eq_affineLineParam
  let f : F → V := fun t ↦ a + t • v
  have hf : Function.Injective f := fun t₁ t₂ heq ↦ by
    have hsub : (t₁ - t₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · ext x
    simp [f, mem_affineLineParam_iff, eq_comm]
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]

/-- In a `2`-dimensional vector space `V` over a finite field `F`, if a finite set `B : Finset V`
contains an affine line `L` and meets every affine line `L' ≠ L` parallel to `L` in a unique
point, then `B.card = 2 * Fintype.card F - 1`. -/
theorem card_eq_two_mul_card_sub_one_of_unique_parallel_inter {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hV : Module.finrank F V = 2)
    {B : Finset V} {L : AffineSubspace F V} (hL : IsAffineLine F L)
    (hLB : (L : Set V) ⊆ (B : Set V))
    (huniq : ∀ L' : AffineSubspace F V, IsAffineLine F L' → L' ∥ L → L' ≠ L →
      ∃! x : V, x ∈ B ∧ x ∈ L') :
    B.card = 2 * Fintype.card F - 1 := by
  classical
  have hquot : Module.finrank F (V ⧸ L.direction) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank L.direction
    rw [hL.finrank_direction, hV] at hq
    omega
  let eQ : (V ⧸ L.direction) ≃ₗ[F] F :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot, Module.finrank_self])
  let π : V →ₗ[F] F := eQ.toLinearMap.comp (Submodule.mkQ L.direction)
  have hker : LinearMap.ker π = L.direction := by
    ext v
    simp [π]
  have hsurj : Function.Surjective π := eQ.surjective.comp (Submodule.mkQ_surjective L.direction)
  obtain ⟨p₀, hp₀⟩ := hL.nonempty
  let c₀ : F := π p₀
  have hmem_L : ∀ x : V, x ∈ L ↔ π x = c₀ := fun x ↦ by
    rw [← AffineSubspace.mk'_eq hp₀, AffineSubspace.mem_mk', vsub_eq_sub, ← hker,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
  have hpart : B.card = ∑ c : F, ({x ∈ B | π x = c} : Finset V).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := B) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ (π x)))
  obtain ⟨TL, hTL_coe, hTL_card⟩ := hL.exists_finset_coe_eq
  have hTL_mem : ∀ y : V, y ∈ TL ↔ y ∈ L := fun y ↦ by
    rw [← Finset.mem_coe, hTL_coe, SetLike.mem_coe]
  have hfiber_c0 : ({x ∈ B | π x = c₀} : Finset V) = TL := by
    ext x
    rw [Finset.mem_filter, ← hmem_L x, hTL_mem x]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hLB hx, hx⟩⟩
  have hfiber_ne : ∀ c : F, c ≠ c₀ → ({x ∈ B | π x = c} : Finset V).card = 1 := fun c hc ↦ by
    obtain ⟨p, hp⟩ := hsurj c
    let Lc : AffineSubspace F V := AffineSubspace.mk' p L.direction
    have hLc_line : IsAffineLine F Lc := by
      rw [isAffineLine_iff, AffineSubspace.direction_mk']
      exact ⟨AffineSubspace.mk'_nonempty p L.direction, hL.finrank_direction⟩
    have hLc_par : Lc ∥ L :=
      (hLc_line.parallel_iff_direction_eq hL).mpr (AffineSubspace.direction_mk' p L.direction)
    have hmem_Lc : ∀ x : V, x ∈ Lc ↔ π x = c := fun x ↦ by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, ← hker, LinearMap.mem_ker, map_sub, sub_eq_zero, hp]
    have hLc_ne : Lc ≠ L := fun hEq ↦ by
      have hpL : p ∈ L := hEq ▸ AffineSubspace.self_mem_mk' p L.direction
      exact hc (hp.symm.trans ((hmem_L p).mp hpL))
    obtain ⟨x₀, ⟨hx₀B, hx₀Lc⟩, hx₀_uniq⟩ := huniq Lc hLc_line hLc_par hLc_ne
    have hsingleton : ({x ∈ B | π x = c} : Finset V) = {x₀} := by
      ext y
      rw [Finset.mem_filter, Finset.mem_singleton, ← hmem_Lc y]
      exact ⟨fun hy ↦ hx₀_uniq y hy, fun hy ↦ hy ▸ ⟨hx₀B, hx₀Lc⟩⟩
    rw [hsingleton, Finset.card_singleton]
  rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), hfiber_c0, hTL_card]
  have hsum_erase :
      (∑ c ∈ Finset.univ.erase c₀, ({x ∈ B | π x = c} : Finset V).card) =
        Fintype.card F - 1 := by
    have hcongr :
        (∑ c ∈ Finset.univ.erase c₀, ({x ∈ B | π x = c} : Finset V).card) =
          ∑ _c ∈ Finset.univ.erase c₀, 1 :=
      Finset.sum_congr rfl fun c hc ↦ hfiber_ne c (Finset.ne_of_mem_erase hc)
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
  rw [hsum_erase]
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Specialization of `card_eq_two_mul_card_sub_one_of_unique_parallel_inter` to `Fin 2 → F`. -/
theorem card_fin_two_eq_two_mul_card_sub_one_of_unique_parallel_inter {F : Type*} [Field F]
    [Fintype F] {B : Finset (Fin 2 → F)} {L : AffineSubspace F (Fin 2 → F)}
    (hL : IsAffineLine F L) (hLB : (L : Set (Fin 2 → F)) ⊆ (B : Set (Fin 2 → F)))
    (huniq : ∀ L' : AffineSubspace F (Fin 2 → F), IsAffineLine F L' → L' ∥ L → L' ≠ L →
      ∃! x : Fin 2 → F, x ∈ B ∧ x ∈ L') :
    B.card = 2 * Fintype.card F - 1 :=
  card_eq_two_mul_card_sub_one_of_unique_parallel_inter (by simp) hL hLB huniq

/-- Specialization of `card_eq_two_mul_card_sub_one_of_unique_parallel_inter` to `F × F`. -/
theorem card_prod_eq_two_mul_card_sub_one_of_unique_parallel_inter {F : Type*} [Field F]
    [Fintype F] {B : Finset (F × F)} {L : AffineSubspace F (F × F)} (hL : IsAffineLine F L)
    (hLB : (L : Set (F × F)) ⊆ (B : Set (F × F)))
    (huniq : ∀ L' : AffineSubspace F (F × F), IsAffineLine F L' → L' ∥ L → L' ≠ L →
      ∃! x : F × F, x ∈ B ∧ x ∈ L') :
    B.card = 2 * Fintype.card F - 1 :=
  card_eq_two_mul_card_sub_one_of_unique_parallel_inter (by simp) hL hLB huniq

end PlanarBlockingCard

end PaperLib.AffineBlocking
