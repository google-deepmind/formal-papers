module

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# General Symplectic Generalized Quadrangle `W(q)` and Its Girth-8 Levi Graph

This module constructs the classical symplectic generalized quadrangle $W(q)$ over an arbitrary
finite field $K$ of cardinality $q = |K|$ on canonical `Projectivization K (Fin 4 → K)` points and
totally isotropic $2$-dimensional subspaces of `Fin 4 → K` under the standard symplectic form
$\omega(x, y) = x_0 y_3 - x_3 y_0 + x_1 y_2 - x_2 y_1$, verifies the generalized quadrangle axioms
`IsGeneralizedQuadrangle (symplecticWBlocks K) q q`, and proves that its bipartite Levi incidence
graph `symplecticLeviGraph K` has $2(q + 1)(q^2 + 1)$ vertices, $(q + 1)^2(q^2 + 1)$ edges, and
extended girth at least $8$. Transporting along a cardinality equivalence yields `Fin`-indexed
bipartite girth-$\ge 8$ graph families for every finite field $K$ and every prime power $p^n$
(via `GaloisField p n`), accompanied by a concrete $30$-vertex, $45$-edge witness over `ZMod 2`.

## Main declarations

- `BlockIncidence.symplecticForm4`, `BlockIncidence.symplecticForm4_apply`,
  `BlockIncidence.isAlt_symplecticForm4`, `BlockIncidence.symplecticForm4_skew`,
  `BlockIncidence.nondegenerate_symplecticForm4`: the standard alternating nondegenerate bilinear
  form $\omega$ on `Fin 4 → K` over any commutative ring `K`.
- `BlockIncidence.symplecticPerp`, `BlockIncidence.mem_symplecticPerp_iff`,
  `BlockIncidence.finrank_symplecticPerp_add`,
  `BlockIncidence.finrank_le_two_of_totallyIsotropic`: symplectic orthogonal complement, dimension
  duality $\dim S^\perp + \dim S = 4$, and the Witt index bound $\dim S \le 2$ for totally
  isotropic subspaces.
- `BlockIncidence.card_projectivization_fin4`, `BlockIncidence.SymplecticLine`,
  `BlockIncidence.symplecticWBlocks`, `BlockIncidence.mem_symplecticWBlocks_iff`,
  `BlockIncidence.collinear_symplecticWBlocks_iff`,
  `BlockIncidence.instIsGeneralizedQuadrangleSymplecticW`,
  `BlockIncidence.card_symplecticLine`: the projective point count $(q + 1)(q^2 + 1)$, totally
  isotropic lines, incidence blocks, collinearity-orthogonality equivalence, `GQ(q, q)` instance,
  and line count $(q + 1)(q^2 + 1)$.
- `BlockIncidence.symplecticLeviGraph`, `BlockIncidence.isBipartite_symplecticLeviGraph`,
  `BlockIncidence.card_symplecticLeviGraph_verts`,
  `BlockIncidence.card_edgeFinset_symplecticLeviGraph`,
  `BlockIncidence.eight_le_egirth_symplecticLeviGraph`,
  `BlockIncidence.exists_bipartite_girth_eight_symplectic`,
  `BlockIncidence.exists_bipartite_girth_eight_prime_pow`,
  `BlockIncidence.symplecticLeviGraph_zmod2_witness`: the bipartite Levi incidence graph of $W(q)$,
  its vertex and edge counts, girth $\ge 8$, `Fin`-indexed and prime-power corollaries, and the
  concrete `ZMod 2` ($30$ vertices, $45$ edges, girth $\ge 8$) witness.
-/

@[expose] public section

namespace BlockIncidence

open scoped LinearAlgebra.Projectivization

section SymplecticForm

/-- The standard alternating bilinear form `ω(x, y) = x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1`
on `Fin 4 → K` over any commutative ring `K`. -/
def symplecticForm4 (K : Type*) [CommRing K] : LinearMap.BilinForm K (Fin 4 → K) :=
  LinearMap.mk₂ K (fun x y ↦ x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `BlockIncidence.symplecticForm4`. -/
lemma symplecticForm4_def (K : Type*) [CommRing K] :
    symplecticForm4 K = LinearMap.mk₂ K
      (fun x y ↦ x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1)
      (fun x y z ↦ by simp only [Pi.add_apply]; ring)
      (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y z ↦ by simp only [Pi.add_apply]; ring)
      (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := rfl

/-- Coordinate evaluation of `BlockIncidence.symplecticForm4`. -/
@[simp, grind =] lemma symplecticForm4_apply {K : Type*} [CommRing K] (x y : Fin 4 → K) :
    symplecticForm4 K x y = x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1 := rfl

/-- `symplecticForm4 K` is alternating (`ω(x, x) = 0`). -/
theorem isAlt_symplecticForm4 (K : Type*) [CommRing K] : (symplecticForm4 K).IsAlt :=
  fun x ↦ by simp only [symplecticForm4_apply]; ring

/-- Diagonal vanishing `ω(x, x) = 0` for `symplecticForm4 K`. -/
@[grind =] lemma symplecticForm4_self {K : Type*} [CommRing K] (x : Fin 4 → K) :
    symplecticForm4 K x x = 0 :=
  isAlt_symplecticForm4 K x

/-- Skew-symmetry `ω(x, y) = -ω(y, x)` of `symplecticForm4 K`. -/
theorem symplecticForm4_skew {K : Type*} [CommRing K] (x y : Fin 4 → K) :
    symplecticForm4 K x y = -symplecticForm4 K y x := by
  simp only [symplecticForm4_apply]; ring

/-- Orthogonality under `symplecticForm4 K` is symmetric. -/
lemma symplecticForm4_eq_zero_comm {K : Type*} [CommRing K] {x y : Fin 4 → K} :
    symplecticForm4 K x y = 0 ↔ symplecticForm4 K y x = 0 :=
  (isAlt_symplecticForm4 K).eq_iff

/-- Every vector orthogonal to all vectors under `symplecticForm4 K` is zero. -/
theorem eq_zero_of_forall_symplecticForm4_eq_zero {K : Type*} [CommRing K] {x : Fin 4 → K}
    (hx : ∀ y : Fin 4 → K, symplecticForm4 K x y = 0) : x = 0 := by
  ext i
  fin_cases i
  · simpa [symplecticForm4_apply] using hx (Pi.single 3 1)
  · simpa [symplecticForm4_apply] using hx (Pi.single 2 1)
  · have h := hx (Pi.single 1 1)
    simp only [symplecticForm4_apply, Pi.single_apply] at h
    exact neg_eq_zero.mp (by simpa using h)
  · have h := hx (Pi.single 0 1)
    simp only [symplecticForm4_apply, Pi.single_apply] at h
    exact neg_eq_zero.mp (by simpa using h)

/-- `symplecticForm4 K` is nondegenerate on `Fin 4 → K`. -/
theorem nondegenerate_symplecticForm4 (K : Type*) [CommRing K] :
    (symplecticForm4 K).Nondegenerate :=
  ⟨fun _ hx ↦ eq_zero_of_forall_symplecticForm4_eq_zero hx,
   fun _ hy ↦ eq_zero_of_forall_symplecticForm4_eq_zero fun z ↦
     symplecticForm4_eq_zero_comm.mp (hy z)⟩

/-- Symplectic orthogonal complement `S⊥` of a submodule `S ≤ (Fin 4 → K)` with respect to
`symplecticForm4 K`. -/
def symplecticPerp {K : Type*} [CommRing K] (S : Submodule K (Fin 4 → K)) :
    Submodule K (Fin 4 → K) :=
  (symplecticForm4 K).orthogonal S

/-- Definitional unfolding of `BlockIncidence.symplecticPerp`. -/
lemma symplecticPerp_def {K : Type*} [CommRing K] (S : Submodule K (Fin 4 → K)) :
    symplecticPerp S = (symplecticForm4 K).orthogonal S := rfl

/-- Membership characterization for `BlockIncidence.symplecticPerp S`. -/
@[simp, grind =] lemma mem_symplecticPerp_iff {K : Type*} [CommRing K]
    (S : Submodule K (Fin 4 → K)) (x : Fin 4 → K) :
    x ∈ symplecticPerp S ↔ ∀ y ∈ S, symplecticForm4 K y x = 0 :=
  Iff.rfl

/-- Right-argument membership characterization for `BlockIncidence.symplecticPerp S`. -/
lemma mem_symplecticPerp_iff_left {K : Type*} [CommRing K]
    (S : Submodule K (Fin 4 → K)) (x : Fin 4 → K) :
    x ∈ symplecticPerp S ↔ ∀ y ∈ S, symplecticForm4 K x y = 0 := by
  simp only [mem_symplecticPerp_iff, symplecticForm4_eq_zero_comm]

/-- `symplecticPerp` is order-reversing. -/
lemma symplecticPerp_le_symplecticPerp {K : Type*} [CommRing K]
    {S T : Submodule K (Fin 4 → K)} (h : S ≤ T) : symplecticPerp T ≤ symplecticPerp S :=
  (symplecticForm4 K).orthogonal_le h

/-- Dimension duality: `finrank K (symplecticPerp S) + finrank K S = 4` over any field `K`. -/
theorem finrank_symplecticPerp_add {K : Type*} [Field K] (S : Submodule K (Fin 4 → K)) :
    Module.finrank K (symplecticPerp S) + Module.finrank K S = 4 := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := symplecticForm4 K) S
  rw [(nondegenerate_symplecticForm4 K).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_fin_fun] at h
  rw [symplecticPerp_def]
  omega

/-- Explicit dimension formula `finrank K (symplecticPerp S) = 4 - finrank K S`. -/
@[simp] theorem finrank_symplecticPerp {K : Type*} [Field K]
    (S : Submodule K (Fin 4 → K)) :
    Module.finrank K (symplecticPerp S) = 4 - Module.finrank K S := by
  have h := finrank_symplecticPerp_add S
  omega

/-- Double orthogonal complement identity `(S⊥)⊥ = S` over any field `K`. -/
@[simp, grind =] theorem symplecticPerp_symplecticPerp {K : Type*} [Field K]
    (S : Submodule K (Fin 4 → K)) :
    symplecticPerp (symplecticPerp S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_symplecticForm4 K)
    (isAlt_symplecticForm4 K).isRefl S

/-- A subspace `S ≤ (Fin 4 → K)` is totally isotropic iff `S ≤ symplecticPerp S`. -/
lemma le_symplecticPerp_iff {K : Type*} [CommRing K] (S : Submodule K (Fin 4 → K)) :
    S ≤ symplecticPerp S ↔ ∀ x ∈ S, ∀ y ∈ S, symplecticForm4 K x y = 0 := by
  constructor
  · intro h x hx y hy; exact h hy x hx
  · intro h x hx y hy; exact h y hy x hx

/-- Every totally isotropic subspace of `(Fin 4 → K, ω)` has dimension at most `2`. -/
theorem finrank_le_two_of_totallyIsotropic {K : Type*} [Field K]
    {S : Submodule K (Fin 4 → K)} (hS : ∀ x ∈ S, ∀ y ∈ S, symplecticForm4 K x y = 0) :
    Module.finrank K S ≤ 2 := by
  have hle : Module.finrank K S ≤ Module.finrank K (symplecticPerp S) :=
    Submodule.finrank_mono ((le_symplecticPerp_iff S).mpr hS)
  have hadd := finrank_symplecticPerp_add S
  omega

/-- Negative witness: no `3`-dimensional subspace of `Fin 4 → K` is totally isotropic. -/
theorem not_totallyIsotropic_of_finrank_three {K : Type*} [Field K]
    {S : Submodule K (Fin 4 → K)} (hdim : Module.finrank K S = 3) :
    ¬ ∀ x ∈ S, ∀ y ∈ S, symplecticForm4 K x y = 0 := fun h ↦ by
  have hle := finrank_le_two_of_totallyIsotropic h
  omega

/-- Every `1`-dimensional subspace `K ∙ v` is contained in its symplectic orthogonal complement. -/
lemma span_singleton_le_symplecticPerp {K : Type*} [CommRing K] (v : Fin 4 → K) :
    Submodule.span K ({v} : Set (Fin 4 → K)) ≤
      symplecticPerp (Submodule.span K ({v} : Set (Fin 4 → K))) := by
  rw [le_symplecticPerp_iff]
  rintro _ hx _ hy
  rw [Submodule.mem_span_singleton] at hx hy
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rw [map_smul, map_smul, LinearMap.smul_apply, symplecticForm4_self, smul_zero, smul_zero]

/-- Symplectic perp of a `1`-dimensional span `K ∙ v` consists of vectors orthogonal to `v`. -/
lemma mem_symplecticPerp_span_singleton_iff {K : Type*} [CommRing K] (v x : Fin 4 → K) :
    x ∈ symplecticPerp (Submodule.span K ({v} : Set (Fin 4 → K))) ↔
      symplecticForm4 K v x = 0 := by
  rw [mem_symplecticPerp_iff]
  refine ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun hv y hy ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  rw [LinearMap.map_smul, LinearMap.smul_apply, hv, smul_zero]

end SymplecticForm

section SymplecticPointsAndLines

/-- Lines of the symplectic generalized quadrangle `W(q)`: totally isotropic `2`-dimensional
subspaces of `(Fin 4 → K, symplecticForm4 K)`. -/
def SymplecticLine (K : Type*) [Field K] : Type _ :=
  { U : Submodule K (Fin 4 → K) //
    Module.finrank K U = 2 ∧ ∀ x ∈ U, ∀ y ∈ U, symplecticForm4 K x y = 0 }

/-- Extensionality for `BlockIncidence.SymplecticLine K`. -/
@[ext] theorem SymplecticLine.ext {K : Type*} [Field K] {U V : SymplecticLine K}
    (h : U.val = V.val) : U = V :=
  Subtype.ext h

/-- The underlying subspace of a `SymplecticLine K` has `finrank = 2`. -/
@[simp] lemma SymplecticLine.finrank_eq {K : Type*} [Field K] (U : SymplecticLine K) :
    Module.finrank K U.val = 2 := U.property.1

/-- The underlying subspace of a `SymplecticLine K` is totally isotropic. -/
lemma SymplecticLine.totallyIsotropic {K : Type*} [Field K] (U : SymplecticLine K)
    {x y : Fin 4 → K} (hx : x ∈ U.val) (hy : y ∈ U.val) : symplecticForm4 K x y = 0 :=
        U.property.2 x hx y hy

/-- Every `SymplecticLine K` is Lagrangian (`U⊥ = U`). -/
@[simp, grind =] theorem SymplecticLine.symplecticPerp_eq {K : Type*} [Field K]
    (U : SymplecticLine K) : symplecticPerp U.val = U.val :=
  (Submodule.eq_of_le_of_finrank_le ((le_symplecticPerp_iff U.val).mpr U.property.2) (by
    rw [finrank_symplecticPerp, U.finrank_eq])).symm

/-- Canonical `e₀, e₁` isotropic coordinate plane in `Fin 4 → K`, witnessing nonemptiness of
`SymplecticLine K`. -/
noncomputable def stdSymplecticLine (K : Type*) [Field K] : SymplecticLine K :=
  let e0 : Fin 4 → K := Pi.single 0 1
  let e1 : Fin 4 → K := Pi.single 1 1
  ⟨Submodule.span K ({e0, e1} : Set (Fin 4 → K)), by
    have hli : LinearIndependent K ![e0, e1] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h0 := congrFun hab 0
      have h1 := congrFun hab 1
      simp only [e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Pi.zero_apply] at h0 h1
      exact ⟨by simpa using h0, by simpa using h1⟩
    have hspan : Submodule.span K ({e0, e1} : Set (Fin 4 → K)) =
        Submodule.span K (Set.range ![e0, e1]) := by
      congr 1; ext x; simp [or_comm]
    refine ⟨?_, ?_⟩
    · rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    · intro x hx y hy
      rw [Submodule.mem_span_pair] at hx hy
      rcases hx with ⟨a₁, b₁, rfl⟩
      rcases hy with ⟨a₂, b₂, rfl⟩
      simp [e0, e1, symplecticForm4_apply]⟩

/-- `SymplecticLine K` is nonempty over any field `K`, witnessed by `stdSymplecticLine K`. -/
instance instNonemptySymplecticLine (K : Type*) [Field K] : Nonempty (SymplecticLine K) :=
  ⟨stdSymplecticLine K⟩

/-- Finiteness of `Submodule K (Fin 4 → K)` over a finite field `K`. -/
private lemma finite_submodule_fin4 (K : Type*) [Field K] [Finite K] :
    Finite (Submodule K (Fin 4 → K)) :=
  Finite.of_injective (fun U : Submodule K (Fin 4 → K) ↦ (U : Set (Fin 4 → K)))
    SetLike.coe_injective

/-- `SymplecticLine K` is finite over any finite field `K`. -/
instance instFiniteSymplecticLine (K : Type*) [Field K] [Finite K] :
    Finite (SymplecticLine K) := by
  have : Finite (Submodule K (Fin 4 → K)) := finite_submodule_fin4 K
  exact Subtype.finite

/-- Canonical noncomputable `Fintype` instance on `Projectivization K (Fin 4 → K)` for finite
`K`. -/
noncomputable instance instFintypeProjectivizationFin4 (K : Type*) [Field K] [Fintype K] :
    Fintype (ℙ K (Fin 4 → K)) :=
  Fintype.ofFinite _

/-- Canonical noncomputable `Fintype` instance on `SymplecticLine K` for finite `K`. -/
noncomputable instance instFintypeSymplecticLine (K : Type*) [Field K] [Fintype K] :
    Fintype (SymplecticLine K) :=
  Fintype.ofFinite _

/-- Point count of `PG(3, K)`: `Fintype.card (ℙ K (Fin 4 → K)) = (q + 1) * (q ^ 2 + 1)`. -/
theorem card_projectivization_fin4 (K : Type*) [Field K] [Fintype K] :
    Fintype.card (ℙ K (Fin 4 → K)) = (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1) := by
  have h := Projectivization.card_of_finrank K (Fin 4 → K)
    (Module.finrank_fin_fun (R := K) (n := 4))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]
  ring

/-- The point block of a symplectic line `U : SymplecticLine K`: all projective points `p` whose
1-dimensional subspace lies inside `U`. -/
noncomputable def symplecticWBlocks (K : Type*) [Field K] [Fintype K]
    (U : SymplecticLine K) : Finset (ℙ K (Fin 4 → K)) :=
  @Finset.filter (ℙ K (Fin 4 → K)) (fun p ↦ p.submodule ≤ U.val)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `BlockIncidence.symplecticWBlocks`. -/
lemma symplecticWBlocks_def (K : Type*) [Field K] [Fintype K]
    (U : SymplecticLine K) :
    symplecticWBlocks K U = @Finset.filter (ℙ K (Fin 4 → K)) (fun p ↦ p.submodule ≤ U.val)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- Projective point `p` lies in `symplecticWBlocks K U` iff `p.submodule ≤ U.1`. -/
@[simp, grind =] lemma mem_symplecticWBlocks_iff {K : Type*} [Field K] [Fintype K]
    {U : SymplecticLine K} {p : ℙ K (Fin 4 → K)} :
    p ∈ symplecticWBlocks K U ↔ p.submodule ≤ U.val := by
  simp [symplecticWBlocks_def]

/-- Equivalent representative criterion: `p ∈ symplecticWBlocks K U` iff `p.rep ∈ U.1`. -/
lemma mem_symplecticWBlocks_iff_rep {K : Type*} [Field K] [Fintype K]
    {U : SymplecticLine K} {p : ℙ K (Fin 4 → K)} :
    p ∈ symplecticWBlocks K U ↔ p.rep ∈ U.val := by
  rw [mem_symplecticWBlocks_iff, p.submodule_eq, Submodule.span_singleton_le_iff_mem]

/-- Helper: `mk K v hv ∈ symplecticWBlocks K U` iff `v ∈ U.1`. -/
lemma mk_mem_symplecticWBlocks_iff {K : Type*} [Field K] [Fintype K]
    {U : SymplecticLine K} {v : Fin 4 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ symplecticWBlocks K U ↔ v ∈ U.val := by
  rw [mem_symplecticWBlocks_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

/-- Any two distinct projective points span a `2`-dimensional subspace. -/
private lemma finrank_sup_submodule_eq_two {K : Type*} [Field K] {p q : ℙ K (Fin 4 → K)}
    (hne : p ≠ q) :
    Module.finrank K (p.submodule ⊔ q.submodule : Submodule K (Fin 4 → K)) = 2 := by
  have hli := Projectivization.linearIndependent_pair_iff_ne.mpr hne
  have hsup : (p.submodule ⊔ q.submodule : Submodule K (Fin 4 → K)) =
      Submodule.span K (Set.range ![p.rep, q.rep]) := by
    rw [p.submodule_eq, q.submodule_eq, ← Submodule.span_union]
    congr 1; ext x; simp [or_comm]
  rw [hsup, finrank_span_eq_card hli, Fintype.card_fin]

/-- Any two orthogonal distinct projective points span a `SymplecticLine K`. -/
private lemma span_two_totallyIsotropic {K : Type*} [Field K] {p q : ℙ K (Fin 4 → K)}
    (hne : p ≠ q) (horth : symplecticForm4 K p.rep q.rep = 0) :
    Module.finrank K (p.submodule ⊔ q.submodule : Submodule K (Fin 4 → K)) = 2 ∧
      ∀ x ∈ (p.submodule ⊔ q.submodule : Submodule K (Fin 4 → K)),
        ∀ y ∈ (p.submodule ⊔ q.submodule : Submodule K (Fin 4 → K)),
          symplecticForm4 K x y = 0 := by
  refine ⟨finrank_sup_submodule_eq_two hne, fun x hx y hy ↦ ?_⟩
  rw [p.submodule_eq, q.submodule_eq, Submodule.mem_sup] at hx hy
  rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hx₁ hx₂ hy₁ hy₂
  rcases hx₁ with ⟨a₁, rfl⟩; rcases hx₂ with ⟨b₁, rfl⟩
  rcases hy₁ with ⟨a₂, rfl⟩; rcases hy₂ with ⟨b₂, rfl⟩
  have horth' : symplecticForm4 K q.rep p.rep = 0 := symplecticForm4_eq_zero_comm.mp horth
  simp only [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply,
    symplecticForm4_self, horth, horth', smul_zero, add_zero]

/-- Two projective points are collinear in `W(q)` iff their representatives are orthogonal under
`symplecticForm4 K`. -/
theorem collinear_symplecticWBlocks_iff {K : Type*} [Field K] [Fintype K]
    (p r : ℙ K (Fin 4 → K)) :
    Collinear (symplecticWBlocks K) p r ↔ symplecticForm4 K p.rep r.rep = 0 := by
  constructor
  · rintro ⟨U, hpU, hrU⟩
    exact U.totallyIsotropic (mem_symplecticWBlocks_iff_rep.mp hpU)
      (mem_symplecticWBlocks_iff_rep.mp hrU)
  · intro horth
    by_cases hpr : p = r
    · subst hpr
      have hdim_perp : Module.finrank K (symplecticPerp p.submodule) = 3 := by
        rw [finrank_symplecticPerp, p.finrank_submodule]
      have hle : p.submodule ≤ symplecticPerp p.submodule := by
        rw [p.submodule_eq]; exact span_singleton_le_symplecticPerp p.rep
      have hne_sub : p.submodule ≠ symplecticPerp p.submodule := fun heq ↦ by
        have h1 := p.finrank_submodule
        rw [heq, hdim_perp] at h1
        omega
      have hlt : p.submodule < symplecticPerp p.submodule := lt_of_le_of_ne hle hne_sub
      obtain ⟨w, hw_perp, hw_not⟩ := exists_mem_notMem_of_lt hlt
      have hw0 : w ≠ 0 := fun h ↦ hw_not (h ▸ p.submodule.zero_mem)
      let q : ℙ K (Fin 4 → K) := Projectivization.mk K w hw0
      have hpq : p ≠ q := fun h ↦ hw_not (by
        rw [h, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self w)
      have hpw : symplecticForm4 K p.rep q.rep = 0 := by
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w hw0
        rw [← ha, Units.smul_def, map_smul, smul_eq_mul]
        have h0 : symplecticForm4 K p.rep w = 0 :=
          (mem_symplecticPerp_iff p.submodule w).mp hw_perp p.rep
            (p.submodule_eq ▸ Submodule.mem_span_singleton_self p.rep)
        rw [h0, mul_zero]
      let U : SymplecticLine K := ⟨p.submodule ⊔ q.submodule, span_two_totallyIsotropic hpq hpw⟩
      exact ⟨U, mem_symplecticWBlocks_iff.mpr le_sup_left,
        mem_symplecticWBlocks_iff.mpr le_sup_left⟩
    · let U : SymplecticLine K := ⟨p.submodule ⊔ r.submodule, span_two_totallyIsotropic hpr horth⟩
      exact ⟨U, mem_symplecticWBlocks_iff.mpr le_sup_left,
        mem_symplecticWBlocks_iff.mpr le_sup_right⟩

/-- Bijection between projective points in `symplecticWBlocks K U` and `ℙ K U.1`. -/
private noncomputable def symplecticWBlocksEquivProj {K : Type*} [Field K] [Fintype K]
    (U : SymplecticLine K) :
    { p : ℙ K (Fin 4 → K) // p ∈ symplecticWBlocks K U } ≃ ℙ K U.val where
  toFun p :=
    Projectivization.mk K ⟨p.val.rep, mem_symplecticWBlocks_iff_rep.mp p.property⟩
      (fun h ↦ p.val.rep_ne_zero (congrArg Subtype.val h))
  invFun v :=
    ⟨Projectivization.map U.val.subtype Subtype.val_injective v, by
      induction v using Projectivization.ind with | h w hw =>
      have hmap : Projectivization.map U.val.subtype Subtype.val_injective
          (Projectivization.mk K w hw) =
          Projectivization.mk K (w : Fin 4 → K) (fun h ↦ hw (Subtype.ext h)) := rfl
      rw [hmap, mk_mem_symplecticWBlocks_iff]
      exact w.property⟩
  left_inv p := by
    ext
    dsimp only
    have hmap : Projectivization.map U.val.subtype Subtype.val_injective
        (Projectivization.mk K ⟨p.val.rep, mem_symplecticWBlocks_iff_rep.mp p.property⟩
          (fun h ↦ p.val.rep_ne_zero (congrArg Subtype.val h))) =
        Projectivization.mk K p.val.rep p.val.rep_ne_zero := rfl
    rw [hmap]
    exact p.val.mk_rep
  right_inv v := by
    induction v using Projectivization.ind with | h w hw =>
    dsimp only
    have hw_ne : (w : Fin 4 → K) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    rw [Projectivization.mk_eq_mk_iff]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (w : Fin 4 → K) hw_ne
    exact ⟨a, Subtype.ext ha⟩

/-- Every line of `W(q)` contains exactly `q + 1` points. -/
theorem card_symplecticWBlocks {K : Type*} [Field K] [Fintype K]
    (U : SymplecticLine K) :
    (symplecticWBlocks K U).card = Fintype.card K + 1 := by
  have h1 : (symplecticWBlocks K U).card = Nat.card (ℙ K U.val) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (symplecticWBlocksEquivProj U)
  rw [h1, Projectivization.card_of_finrank_two K U.val U.finrank_eq, Nat.card_eq_fintype_card]

/-- Bijection between lines of `W(q)` through `p` and `1`-dimensional subspaces of the quotient
`symplecticPerp p.submodule ⧸ p.submodule`. -/
private noncomputable def pointPencilEquivProjQuot {K : Type*} [Field K] [Fintype K]
    (p : ℙ K (Fin 4 → K)) :
    { U : SymplecticLine K // U ∈ pointPencil (symplecticWBlocks K) p } ≃
      ℙ K (symplecticPerp p.submodule ⧸
        p.submodule.comap (symplecticPerp p.submodule).subtype) := by
  let P := symplecticPerp p.submodule
  let L₁ : Submodule K P := p.submodule.comap P.subtype
  let qmap : P →ₗ[K] (P ⧸ L₁) := Submodule.mkQ L₁
  have hle_p : p.submodule ≤ P := by
    change p.submodule ≤ symplecticPerp p.submodule
    rw [p.submodule_eq]
    exact span_singleton_le_symplecticPerp p.rep
  have hmap_L₁ : L₁.map P.subtype = p.submodule := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle_p]
  have hfin_L₁ : Module.finrank K L₁ = 1 := by
    rw [← Submodule.finrank_map_subtype_eq P L₁, hmap_L₁, p.finrank_submodule]
  let f : { U : SymplecticLine K // U ∈ pointPencil (symplecticWBlocks K) p } →
      ℙ K (P ⧸ L₁) := fun U ↦
    let Usub : Submodule K P := U.val.val.comap P.subtype
    have hU_le_P : U.val.val ≤ P := by
      have hpU : p.submodule ≤ U.val.val :=
          mem_symplecticWBlocks_iff.mp ((mem_pointPencil _).mp U.property)
      have h1 := symplecticPerp_le_symplecticPerp hpU
      rwa [U.val.symplecticPerp_eq] at h1
    have hL₁_le : L₁ ≤ Usub := fun x hx ↦
      mem_symplecticWBlocks_iff.mp ((mem_pointPencil _).mp U.property) hx
    have hfin_Usub : Module.finrank K Usub = 2 := by
      have hmapU : Usub.map P.subtype = U.val.val := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hU_le_P]
      rw [← Submodule.finrank_map_subtype_eq P Usub, hmapU, U.val.finrank_eq]
    have hfin_img : Module.finrank K (Usub.map qmap) = 1 := by
      have hker : LinearMap.ker (qmap.domRestrict Usub) = L₁.comap Usub.subtype := by
        ext ⟨x, hx⟩; simp [qmap, Submodule.mkQ_apply]
      have hfin_ker : Module.finrank K (LinearMap.ker (qmap.domRestrict Usub)) = 1 := by
        rw [hker]
        have hmapK : (L₁.comap Usub.subtype).map Usub.subtype = L₁ := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hL₁_le]
        rw [← Submodule.finrank_map_subtype_eq Usub, hmapK, hfin_L₁]
      have hrange : LinearMap.range (qmap.domRestrict Usub) = Usub.map qmap := by
        ext z; simp [Submodule.mem_map]
      have hrk := LinearMap.finrank_range_add_finrank_ker (qmap.domRestrict Usub)
      rw [hrange, hfin_ker, hfin_Usub] at hrk
      omega
    Projectivization.mk'' (Usub.map qmap) hfin_img
  have hf_sub : ∀ U : { U : SymplecticLine K // U ∈ pointPencil (symplecticWBlocks K) p },
      (f U).submodule = (U.val.val.comap P.subtype).map qmap := fun U ↦
    Projectivization.submodule_mk'' _ _
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro U₁ U₂ hEq
    have hsubEq : (U₁.val.val.comap P.subtype).map qmap =
        (U₂.val.val.comap P.subtype).map qmap := by
      rw [← hf_sub U₁, ← hf_sub U₂, hEq]
    have hp₁ : p.submodule ≤ U₁.val.val :=
        mem_symplecticWBlocks_iff.mp ((mem_pointPencil _).mp U₁.property)
    have hp₂ : p.submodule ≤ U₂.val.val :=
        mem_symplecticWBlocks_iff.mp ((mem_pointPencil _).mp U₂.property)
    have hU₁P : U₁.val.val ≤ P := U₁.val.symplecticPerp_eq ▸ symplecticPerp_le_symplecticPerp hp₁
    have hU₂P : U₂.val.val ≤ P := U₂.val.symplecticPerp_eq ▸ symplecticPerp_le_symplecticPerp hp₂
    have hcomap : U₁.val.val.comap P.subtype = U₂.val.val.comap P.subtype := by
      have hker : LinearMap.ker qmap = L₁ := Submodule.ker_mkQ L₁
      have h1 := congrArg (Submodule.comap qmap) hsubEq
      rw [Submodule.comap_map_eq, Submodule.comap_map_eq, hker,
        sup_eq_left.mpr (fun x hx ↦ hp₁ hx), sup_eq_left.mpr (fun x hx ↦ hp₂ hx)] at h1
      exact h1
    apply Subtype.ext; apply SymplecticLine.ext
    have hm₁ : (U₁.val.val.comap P.subtype).map P.subtype = U₁.val.val := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hU₁P]
    have hm₂ : (U₂.val.val.comap P.subtype).map P.subtype = U₂.val.val := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hU₂P]
    rw [← hm₁, ← hm₂, hcomap]
  · intro y
    let H : Submodule K (P ⧸ L₁) := y.submodule
    let Wsub : Submodule K P := H.comap qmap
    let W : Submodule K (Fin 4 → K) := Wsub.map P.subtype
    have hL₁_le_Wsub : L₁ ≤ Wsub := fun x hx ↦ by
      change qmap x ∈ H
      rw [show qmap x = 0 from (Submodule.Quotient.mk_eq_zero L₁).mpr hx]
      exact H.zero_mem
    have hmap_Wsub : Wsub.map qmap = H :=
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective L₁) H
    have hfin_Wsub : Module.finrank K Wsub = 2 := by
      have hker : LinearMap.ker (qmap.domRestrict Wsub) = L₁.comap Wsub.subtype := by
        ext ⟨x, hx⟩; simp [qmap, Submodule.mkQ_apply]
      have hfin_ker : Module.finrank K (LinearMap.ker (qmap.domRestrict Wsub)) = 1 := by
        rw [hker]
        have hmapK : (L₁.comap Wsub.subtype).map Wsub.subtype = L₁ := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hL₁_le_Wsub]
        rw [← Submodule.finrank_map_subtype_eq Wsub, hmapK, hfin_L₁]
      have hrange : LinearMap.range (qmap.domRestrict Wsub) = H := by
        rw [← hmap_Wsub]; ext z; simp [Submodule.mem_map]
      have hrk := LinearMap.finrank_range_add_finrank_ker (qmap.domRestrict Wsub)
      rw [hrange, hfin_ker, y.finrank_submodule] at hrk
      omega
    have hfin_W : Module.finrank K W = 2 := by
      rw [Submodule.finrank_map_subtype_eq, hfin_Wsub]
    have hp_le_W : p.submodule ≤ W := by
      rw [← hmap_L₁]; exact Submodule.map_mono hL₁_le_Wsub
    have hW_iso : ∀ u ∈ W, ∀ v ∈ W, symplecticForm4 K u v = 0 := by
      obtain ⟨w₀, hw₀_mem, hw₀_not⟩ : ∃ w₀ ∈ W, w₀ ∉ p.submodule :=
        exists_mem_notMem_of_lt (lt_of_le_of_ne hp_le_W fun heq ↦ by
          have h1 := p.finrank_submodule; rw [heq, hfin_W] at h1; omega)
      have hw₀_ne : w₀ ≠ 0 := fun h ↦ hw₀_not (h ▸ p.submodule.zero_mem)
      let q₀ : ℙ K (Fin 4 → K) := Projectivization.mk K w₀ hw₀_ne
      have hpq₀ : p ≠ q₀ := fun h ↦ hw₀_not (by
        rw [h, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self w₀)
      have hspan_le : p.submodule ⊔ q₀.submodule ≤ W := by
        refine sup_le hp_le_W ?_
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact hw₀_mem
      have hW_eq : p.submodule ⊔ q₀.submodule = W :=
        Submodule.eq_of_le_of_finrank_le hspan_le (by
          rw [finrank_sup_submodule_eq_two hpq₀, hfin_W])
      have hw₀_P : w₀ ∈ P := by
        rcases hw₀_mem with ⟨⟨w', hw'⟩, _, rfl⟩; exact hw'
      have hpq₀_orth : symplecticForm4 K p.rep q₀.rep = 0 := by
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w₀ hw₀_ne
        rw [← ha, Units.smul_def, map_smul, smul_eq_mul]
        have h0 : symplecticForm4 K p.rep w₀ = 0 :=
          (mem_symplecticPerp_iff p.submodule w₀).mp hw₀_P p.rep
            (p.submodule_eq ▸ Submodule.mem_span_singleton_self p.rep)
        rw [h0, mul_zero]
      rw [← hW_eq]
      exact (span_two_totallyIsotropic hpq₀ hpq₀_orth).2
    let U : SymplecticLine K := ⟨W, hfin_W, hW_iso⟩
    have hU_mem : U ∈ pointPencil (symplecticWBlocks K) p :=
      (mem_pointPencil _).mpr (mem_symplecticWBlocks_iff.mpr hp_le_W)
    refine ⟨⟨U, hU_mem⟩, ?_⟩
    apply Projectivization.submodule_injective
    rw [hf_sub]
    have hcomap_W : W.comap P.subtype = Wsub :=
      Submodule.comap_map_eq_of_injective Subtype.val_injective Wsub
    change (W.comap P.subtype).map qmap = H
    rw [hcomap_W, hmap_Wsub]

/-- Every point of `W(q)` lies on exactly `q + 1` symplectic lines. -/
theorem card_pointPencil_symplecticWBlocks {K : Type*} [Field K] [Fintype K]
    (p : ℙ K (Fin 4 → K)) :
    (pointPencil (symplecticWBlocks K) p).card = Fintype.card K + 1 := by
  let P := symplecticPerp p.submodule
  let L₁ : Submodule K P := p.submodule.comap P.subtype
  have hle_p : p.submodule ≤ P := by
    change p.submodule ≤ symplecticPerp p.submodule
    rw [p.submodule_eq]
    exact span_singleton_le_symplecticPerp p.rep
  have hmap_L₁ : L₁.map P.subtype = p.submodule := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle_p]
  have hfin_L₁ : Module.finrank K L₁ = 1 := by
    rw [← Submodule.finrank_map_subtype_eq P L₁, hmap_L₁, p.finrank_submodule]
  have hfin_P : Module.finrank K P = 3 := by
    rw [finrank_symplecticPerp, p.finrank_submodule]
  have hfin_quot : Module.finrank K (P ⧸ L₁) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank L₁
    omega
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (pointPencilEquivProjQuot p),
    Projectivization.card_of_finrank_two K (P ⧸ L₁) hfin_quot, Nat.card_eq_fintype_card]

/-- The general symplectic geometry `W(q)` over any finite field `K` (`q = Fintype.card K`) is a
generalized quadrangle of order `(q, q)`. -/
instance instIsGeneralizedQuadrangleSymplecticW {K : Type*} [Field K] [Fintype K] :
    IsGeneralizedQuadrangle (symplecticWBlocks K) (Fintype.card K) (Fintype.card K) where
  lines_nonempty := ⟨stdSymplecticLine K, Finset.mem_univ _⟩
  card_lines := card_symplecticWBlocks
  card_pointPencil := card_pointPencil_symplecticWBlocks
  inter_lines_subsingleton U₁ U₂ hne p hp r hr := by
    by_contra hpr
    have hp₁ : p.submodule ≤ U₁.val := mem_symplecticWBlocks_iff.mp hp.1
    have hp₂ : p.submodule ≤ U₂.val := mem_symplecticWBlocks_iff.mp hp.2
    have hr₁ : r.submodule ≤ U₁.val := mem_symplecticWBlocks_iff.mp hr.1
    have hr₂ : r.submodule ≤ U₂.val := mem_symplecticWBlocks_iff.mp hr.2
    have hdim2 : Module.finrank K (p.submodule ⊔ r.submodule : Submodule K (Fin 4 → K)) = 2 :=
      finrank_sup_submodule_eq_two hpr
    have h1 : p.submodule ⊔ r.submodule = U₁.val :=
      Submodule.eq_of_le_of_finrank_le (sup_le hp₁ hr₁) (by rw [hdim2, U₁.finrank_eq])
    have h2 : p.submodule ⊔ r.submodule = U₂.val :=
      Submodule.eq_of_le_of_finrank_le (sup_le hp₂ hr₂) (by rw [hdim2, U₂.finrank_eq])
    exact hne (SymplecticLine.ext (h1.symm.trans h2))
  existsUnique_collinear_on_line p U hpU := by
    have hnot_le : ¬ U.val ≤ symplecticPerp p.submodule := fun hle ↦ by
      have h1 := symplecticPerp_le_symplecticPerp hle
      rw [symplecticPerp_symplecticPerp, U.symplecticPerp_eq] at h1
      exact hpU (mem_symplecticWBlocks_iff.mpr h1)
    have hsup : U.val ⊔ symplecticPerp p.submodule = ⊤ := by
      have hlt : symplecticPerp p.submodule < U.val ⊔ symplecticPerp p.submodule :=
        lt_of_le_of_ne le_sup_right fun heq ↦ hnot_le (le_sup_left.trans heq.symm.le)
      have hdim_gt : 3 < Module.finrank K (U.val ⊔ symplecticPerp p.submodule :
          Submodule K (Fin 4 → K)) := by
        have hlt_rk := Submodule.finrank_lt_finrank_of_lt hlt
        rw [finrank_symplecticPerp, p.finrank_submodule] at hlt_rk
        omega
      have hdim_le : Module.finrank K (U.val ⊔ symplecticPerp p.submodule :
          Submodule K (Fin 4 → K)) ≤ 4 := by
        simpa [Module.finrank_fin_fun] using
          Submodule.finrank_le (U.val ⊔ symplecticPerp p.submodule : Submodule K (Fin 4 → K))
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hdim_inf : Module.finrank K (U.val ⊓ symplecticPerp p.submodule : Submodule K (Fin 4 →
        K)) =
        1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U.val (symplecticPerp p.submodule)
      rw [hsup, finrank_top, Module.finrank_fin_fun, U.finrank_eq, finrank_symplecticPerp,
        p.finrank_submodule] at h
      omega
    let y : ℙ K (Fin 4 → K) :=
      Projectivization.mk'' (U.val ⊓ symplecticPerp p.submodule) hdim_inf
    have hy_sub : y.submodule = U.val ⊓ symplecticPerp p.submodule :=
      Projectivization.submodule_mk'' _ _
    have hyU : y ∈ symplecticWBlocks K U :=
      mem_symplecticWBlocks_iff.mpr (hy_sub ▸ inf_le_left)
    have hy_col : Collinear (symplecticWBlocks K) p y := by
      rw [collinear_symplecticWBlocks_iff]
      have hy_perp : y.rep ∈ symplecticPerp p.submodule :=
        (hy_sub ▸ inf_le_right) (y.submodule_eq ▸ Submodule.mem_span_singleton_self y.rep)
      exact (mem_symplecticPerp_iff p.submodule y.rep).mp hy_perp p.rep
        (p.submodule_eq ▸ Submodule.mem_span_singleton_self p.rep)
    refine ⟨y, ⟨hyU, hy_col⟩, fun z ⟨hzU, hz_col⟩ ↦ ?_⟩
    have hz_perp : z.submodule ≤ symplecticPerp p.submodule := by
      rw [z.submodule_eq, Submodule.span_singleton_le_iff_mem, mem_symplecticPerp_iff]
      intro v hv
      rw [p.submodule_eq, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      rw [map_smul, LinearMap.smul_apply, (collinear_symplecticWBlocks_iff p z).mp hz_col,
        smul_zero]
    have hz_le : z.submodule ≤ y.submodule :=
      hy_sub ▸ le_inf (mem_symplecticWBlocks_iff.mp hzU) hz_perp
    exact Projectivization.submodule_injective
      (Submodule.eq_of_le_of_finrank_le hz_le (by rw [z.finrank_submodule, y.finrank_submodule]))

/-- Number of lines of `W(q)`: `Fintype.card (SymplecticLine K) = (q + 1) * (q ^ 2 + 1)`. -/
theorem card_symplecticLine (K : Type*) [Field K] [Fintype K] :
    Fintype.card (SymplecticLine K) = (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1) := by
  classical
  have h := IsGeneralizedQuadrangle.card_lines_eq (blocks := symplecticWBlocks K)
    (s := Fintype.card K) (t := Fintype.card K)
  simpa [sq] using h

end SymplecticPointsAndLines

section SymplecticLeviGraph

/-- The bipartite Levi incidence graph of the symplectic generalized quadrangle `W(q)` on
`ℙ K (Fin 4 → K) ⊕ SymplecticLine K`, where `Sum.inl p` is adjacent to `Sum.inr U` iff
`p ∈ symplecticWBlocks K U`. -/
def symplecticLeviGraph (K : Type*) [Field K] [Fintype K] :
    SimpleGraph (ℙ K (Fin 4 → K) ⊕ SymplecticLine K) where
  Adj
    | Sum.inl p, Sum.inr U => p ∈ symplecticWBlocks K U
    | Sum.inr U, Sum.inl p => p ∈ symplecticWBlocks K U
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Definitional unfolding of adjacency in `BlockIncidence.symplecticLeviGraph K`. -/
lemma symplecticLeviGraph_def (K : Type*) [Field K] [Fintype K] :
    (symplecticLeviGraph K).Adj = fun u v ↦ match u, v with
      | Sum.inl p, Sum.inr U => p ∈ symplecticWBlocks K U
      | Sum.inr U, Sum.inl p => p ∈ symplecticWBlocks K U
      | _, _ => False := rfl

/-- Point-to-line adjacency in `symplecticLeviGraph K`. -/
@[simp, grind =] lemma symplecticLeviGraph_adj_inl_inr {K : Type*} [Field K] [Fintype K]
    {p : ℙ K (Fin 4 → K)} {U : SymplecticLine K} :
    (symplecticLeviGraph K).Adj (Sum.inl p) (Sum.inr U) ↔ p ∈ symplecticWBlocks K U := Iff.rfl

/-- Line-to-point adjacency in `symplecticLeviGraph K`. -/
@[simp, grind =] lemma symplecticLeviGraph_adj_inr_inl {K : Type*} [Field K] [Fintype K]
    {U : SymplecticLine K} {p : ℙ K (Fin 4 → K)} :
    (symplecticLeviGraph K).Adj (Sum.inr U) (Sum.inl p) ↔ p ∈ symplecticWBlocks K U := Iff.rfl

/-- No two points are adjacent in `symplecticLeviGraph K`. -/
@[simp] lemma not_symplecticLeviGraph_adj_inl_inl {K : Type*} [Field K] [Fintype K]
    {p₁ p₂ : ℙ K (Fin 4 → K)} :
    ¬ (symplecticLeviGraph K).Adj (Sum.inl p₁) (Sum.inl p₂) := id

/-- No two lines are adjacent in `symplecticLeviGraph K`. -/
@[simp] lemma not_symplecticLeviGraph_adj_inr_inr {K : Type*} [Field K] [Fintype K]
    {U₁ U₂ : SymplecticLine K} :
    ¬ (symplecticLeviGraph K).Adj (Sum.inr U₁) (Sum.inr U₂) := id

/-- Canonical graph isomorphism identifying `symplecticLeviGraph K` with
`Configuration.leviGraph (ℙ K (Fin 4 → K)) (Line (symplecticWBlocks K))`. -/
noncomputable def symplecticLeviGraphIsoConfig (K : Type*) [Field K] [Fintype K] :
    symplecticLeviGraph K ≃g
      Configuration.leviGraph (ℙ K (Fin 4 → K)) (Line (symplecticWBlocks K)) where
  toEquiv := Equiv.sumCongr (Equiv.refl _) (Line.equiv (symplecticWBlocks K)).symm
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

/-- `symplecticLeviGraph K` is bipartite. -/
theorem isBipartite_symplecticLeviGraph (K : Type*) [Field K] [Fintype K] :
    (symplecticLeviGraph K).IsBipartite := by
  refine (SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ?_).colorable
  intro u v hadj
  cases u <;> cases v <;> simp_all

/-- `symplecticLeviGraph K` is `(q + 1)`-regular. -/
theorem isRegularOfDegree_symplecticLeviGraph (K : Type*) [Field K] [Fintype K]
    [(symplecticLeviGraph K).LocallyFinite] :
    (symplecticLeviGraph K).IsRegularOfDegree (Fintype.card K + 1) := by
  intro u
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  have hdeg := Nat.card_congr ((symplecticLeviGraphIsoConfig K).mapNeighborSet u)
  rw [hdeg]
  rcases u with p | U
  · have heq : symplecticLeviGraphIsoConfig K (Sum.inl p) = Sum.inl p := rfl
    rw [heq, Configuration.natCard_neighborSet_leviGraph_inl, Line.lineCount_eq,
      card_pointPencil_symplecticWBlocks]
  · have heq : symplecticLeviGraphIsoConfig K (Sum.inr U) = Sum.inr ⟨U⟩ := rfl
    rw [heq, Configuration.natCard_neighborSet_leviGraph_inr, Line.pointCount_eq,
      card_symplecticWBlocks]

/-- Vertex count of `symplecticLeviGraph K`: `2 * (q + 1) * (q ^ 2 + 1)`. -/
theorem card_symplecticLeviGraph_verts (K : Type*) [Field K] [Fintype K] :
    Fintype.card (ℙ K (Fin 4 → K) ⊕ SymplecticLine K) =
      2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1) := by
  rw [Fintype.card_sum, card_projectivization_fin4, card_symplecticLine]
  ring

/-- Edge count of `symplecticLeviGraph K`: `(q + 1) ^ 2 * (q ^ 2 + 1)`. -/
theorem card_edgeFinset_symplecticLeviGraph (K : Type*) [Field K] [Fintype K]
    [instEdge : Fintype (symplecticLeviGraph K).edgeSet] :
    (symplecticLeviGraph K).edgeFinset.card =
      (Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1) := by
  classical
  have hsum := (symplecticLeviGraph K).sum_degrees_eq_twice_card_edges
  have hreg := isRegularOfDegree_symplecticLeviGraph K
  have hcard : ∑ u : ℙ K (Fin 4 → K) ⊕ SymplecticLine K, (symplecticLeviGraph K).degree u =
      2 * ((Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1)) := by
    rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_symplecticLeviGraph_verts]
    ring
  have hcl : @Fintype.card (symplecticLeviGraph K).edgeSet
      (symplecticLeviGraph K).fintypeEdgeSet =
      (Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1) := by
    have h2 : 2 * @Fintype.card (symplecticLeviGraph K).edgeSet
        (symplecticLeviGraph K).fintypeEdgeSet =
        2 * ((Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1)) := by
      rw [← @SimpleGraph.edgeFinset_card _ (symplecticLeviGraph K)
        (symplecticLeviGraph K).fintypeEdgeSet, ← hsum, hcard]
    exact Nat.mul_left_cancel two_pos h2
  rw [@SimpleGraph.edgeFinset_card _ (symplecticLeviGraph K) instEdge]
  exact (@Fintype.card_congr _ _ instEdge (symplecticLeviGraph K).fintypeEdgeSet
    (Equiv.refl _)).trans hcl

/-- No `6`-cycle starting at a point vertex exists in the Levi graph of any generalized
quadrangle. -/
private lemma not_isCycle_length_six_inl {P L : Type*} [Fintype L] {blocks : L → Finset P}
    {s t : ℕ} [hQ : IsGeneralizedQuadrangle blocks s t] {p₁ : P}
    {w : (Configuration.leviGraph P (Line blocks)).Walk (Sum.inl p₁) (Sum.inl p₁)}
    (hw : w.IsCycle) : w.length ≠ 6 := by
  intro hlen
  rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | ⟨he, _ | ⟨hf, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  · rename_i v₁ v₂ v₃ v₄ v₅
    have hnd := hw.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases v₁ with _ | l₁
    · exact ha
    · rcases v₂ with p₂ | _
      · rcases v₃ with _ | l₂
        · exact hc
        · rcases v₄ with p₃ | _
          · rcases v₅ with _ | l₃
            · exact he
            · obtain ⟨⟨_, hl₁₂, _, hl₁₃, _⟩, ⟨_, hp₂₃, _, hp₂₁⟩, ⟨_, hl₂₃, _⟩, ⟨_, hp₃₁⟩, _, _⟩ :=
                hnd
              have hp₂_ne_p₃ : p₂ ≠ p₃ := fun h ↦ hp₂₃ (congrArg Sum.inl h)
              have hl₁_ne_l₂ : l₁.index ≠ l₂.index := fun h ↦ hl₁₂ (congrArg Sum.inr (Line.ext h))
              have hp₁_not_l₂ : p₁ ∉ blocks l₂.index := fun hp₁l₂ ↦
                hl₁_ne_l₂ (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := s)
                  (t := t) (fun h ↦ hp₂₁ (congrArg Sum.inl h.symm)) ha hb hp₁l₂ hc)
              have hcol₁₂ : Collinear blocks p₁ p₂ := ⟨l₁.index, ha, hb⟩
              have hcol₁₃ : Collinear blocks p₁ p₃ := ⟨l₃.index, hf, he⟩
              exact hp₂_ne_p₃ ((hQ.existsUnique_collinear_on_line p₁ l₂.index hp₁_not_l₂).unique
                ⟨hc, hcol₁₂⟩ ⟨hd, hcol₁₃⟩)
          · exact hd
      · exact hb

/-- The Levi graph of any generalized quadrangle has extended girth at least `8`. -/
theorem eight_le_egirth_leviGraph_of_isGeneralizedQuadrangle {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [IsGeneralizedQuadrangle blocks s t] :
    (8 : ℕ∞) ≤ (Configuration.leviGraph P (Line blocks)).egirth := by
  classical
  have hpl : Configuration.PartialLinear P (Line blocks) :=
    IsGeneralizedQuadrangle.partialLinear_of_isGeneralizedQuadrangle
      (blocks := blocks) (s := s) (t := t)
  have h6 : (6 : ℕ∞) ≤ (Configuration.leviGraph P (Line blocks)).egirth :=
    Configuration.six_le_egirth_leviGraph_iff_partialLinear.mpr hpl
  rw [SimpleGraph.le_egirth]
  intro u w hw
  have hge6 : 6 ≤ w.length := Nat.cast_le.mp (SimpleGraph.le_egirth.mp h6 u w hw)
  obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_self w
  have hne6 : w.length ≠ 6 := by
    rcases u with p₁ | l₁
    · exact not_isCycle_length_six_inl (blocks := blocks) (s := s) (t := t) hw
    · intro hlen
      rcases w with _ | ⟨ha, w'⟩
      · simp at hlen
      · rename_i v₁
        rcases v₁ with p₁ | _
        · have hmem : Sum.inl p₁ ∈ (SimpleGraph.Walk.cons ha w').support := by simp
          let wrot := (SimpleGraph.Walk.cons ha w').rotate (Sum.inl p₁) hmem
          have hwrot : wrot.IsCycle := hw.rotate hmem
          have hrot_len : wrot.length = 6 := by
            simpa [wrot] using hlen
          exact not_isCycle_length_six_inl (blocks := blocks) (s := s) (t := t) hwrot hrot_len
        · exact ha
  change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
  exact Nat.cast_le.mpr (by omega)

/-- The bipartite Levi incidence graph `symplecticLeviGraph K` of `W(q)` has extended girth at
least `8`. -/
theorem eight_le_egirth_symplecticLeviGraph (K : Type*) [Field K] [Fintype K] :
    (8 : ℕ∞) ≤ (symplecticLeviGraph K).egirth := by
  rw [(symplecticLeviGraphIsoConfig K).egirth_eq]
  exact eight_le_egirth_leviGraph_of_isGeneralizedQuadrangle
    (blocks := symplecticWBlocks K) (s := Fintype.card K) (t := Fintype.card K)

/-- `Fin`-indexed bipartite girth-`8` graph corollary for any finite field `K` (`q = #K`): there
exists a bipartite simple graph on `Fin (2 * (q + 1) * (q ^ 2 + 1))` with extended girth at least
`8` and `(q + 1) ^ 2 * (q ^ 2 + 1)` edges. -/
theorem exists_bipartite_girth_eight_symplectic (K : Type*) [Field K] [Fintype K] :
    ∃ G : SimpleGraph (Fin (2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1))),
      G.IsBipartite ∧ (8 : ℕ∞) ≤ G.egirth ∧
        ∀ [Fintype G.edgeSet], G.edgeFinset.card =
          (Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1) := by
  classical
  let e : (ℙ K (Fin 4 → K) ⊕ SymplecticLine K) ≃
      Fin (2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1)) :=
    (Fintype.equivFin _).trans (finCongr (card_symplecticLeviGraph_verts K))
  let G : SimpleGraph (Fin (2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1))) :=
    (symplecticLeviGraph K).map e.toEmbedding
  have hiso : symplecticLeviGraph K ≃g G :=
    SimpleGraph.Iso.map e (symplecticLeviGraph K)
  refine ⟨G, ?_, ?_, ?_⟩
  · obtain ⟨c⟩ := isBipartite_symplecticLeviGraph K
    exact ⟨c.comp hiso.symm.toHom⟩
  · rw [← hiso.egirth_eq]
    exact eight_le_egirth_symplecticLeviGraph K
  · intro _
    rw [← hiso.card_edgeFinset_eq]
    exact card_edgeFinset_symplecticLeviGraph K

/-- Prime-power bipartite girth-`8` graph family via `GaloisField p n`: for every prime `p` and
`1 ≤ n`, there exists a bipartite simple graph on `Fin (2 * (p ^ n + 1) * ((p ^ n) ^ 2 + 1))`
with extended girth at least `8` and `(p ^ n + 1) ^ 2 * ((p ^ n) ^ 2 + 1)` edges. -/
theorem exists_bipartite_girth_eight_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin (2 * (p ^ n + 1) * ((p ^ n) ^ 2 + 1))),
      G.IsBipartite ∧ (8 : ℕ∞) ≤ G.egirth ∧
        ∀ [Fintype G.edgeSet], G.edgeFinset.card =
          (p ^ n + 1) ^ 2 * ((p ^ n) ^ 2 + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (by omega)
  have hcard_verts : Fintype.card (ℙ (GaloisField p n) (Fin 4 → GaloisField p n) ⊕
      SymplecticLine (GaloisField p n)) = 2 * (p ^ n + 1) * ((p ^ n) ^ 2 + 1) := by
    rw [card_symplecticLeviGraph_verts (GaloisField p n), hcard]
  let e : (ℙ (GaloisField p n) (Fin 4 → GaloisField p n) ⊕ SymplecticLine (GaloisField p n)) ≃
      Fin (2 * (p ^ n + 1) * ((p ^ n) ^ 2 + 1)) :=
    (Fintype.equivFin _).trans (finCongr hcard_verts)
  let G : SimpleGraph (Fin (2 * (p ^ n + 1) * ((p ^ n) ^ 2 + 1))) :=
    (symplecticLeviGraph (GaloisField p n)).map e.toEmbedding
  have hiso : symplecticLeviGraph (GaloisField p n) ≃g G :=
    SimpleGraph.Iso.map e (symplecticLeviGraph (GaloisField p n))
  refine ⟨G, ?_, ?_, ?_⟩
  · obtain ⟨c⟩ := isBipartite_symplecticLeviGraph (GaloisField p n)
    exact ⟨c.comp hiso.symm.toHom⟩
  · rw [← hiso.egirth_eq]
    exact eight_le_egirth_symplecticLeviGraph (GaloisField p n)
  · intro _
    rw [← hiso.card_edgeFinset_eq, card_edgeFinset_symplecticLeviGraph (GaloisField p n), hcard]

/-- Concrete `[Nontrivial]` witness over `ZMod 2`: `symplecticLeviGraph (ZMod 2)` is a bipartite
`3`-regular graph on `30` vertices with `45` edges and extended girth at least `8` (Tutte's
`(3, 8)`-cage). -/
theorem symplecticLeviGraph_zmod2_witness :
    Nontrivial (ℙ (ZMod 2) (Fin 4 → ZMod 2) ⊕ SymplecticLine (ZMod 2)) ∧
    (symplecticLeviGraph (ZMod 2)).IsBipartite ∧
    Fintype.card (ℙ (ZMod 2) (Fin 4 → ZMod 2) ⊕ SymplecticLine (ZMod 2)) = 30 ∧
    (∀ [Fintype (symplecticLeviGraph (ZMod 2)).edgeSet],
      (symplecticLeviGraph (ZMod 2)).edgeFinset.card = 45) ∧
    (8 : ℕ∞) ≤ (symplecticLeviGraph (ZMod 2)).egirth := by
  have hverts : Fintype.card (ℙ (ZMod 2) (Fin 4 → ZMod 2) ⊕ SymplecticLine (ZMod 2)) = 30 := by
    rw [card_symplecticLeviGraph_verts (ZMod 2), ZMod.card]; norm_num
  refine ⟨Fintype.one_lt_card_iff_nontrivial.mp (by omega),
    isBipartite_symplecticLeviGraph (ZMod 2), hverts, ?_,
    eight_le_egirth_symplecticLeviGraph (ZMod 2)⟩
  intro _
  rw [card_edgeFinset_symplecticLeviGraph (ZMod 2), ZMod.card]
  norm_num

end SymplecticLeviGraph

end BlockIncidence
