module

public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

/-!
# Projective Zero Loci over Arbitrary Fields

This module develops field-polymorphic projective zero loci `Projectivization.zeroLocus` of
multivariate polynomial families over arbitrary fields `K` and arbitrary coordinate index types `κ`,
generalizing `TauCeti.complexProjectiveZeroLocus` beyond `ℂ` and finite `Fin N`: homogeneous
representative criteria, standard affine chart dehomogenization equations, empty/constant edge
cases, ideal and radical power invariance, disjoint-sum and indexed intersections, pullback along
injective `K`-linear coordinate maps, and a concrete separation witness over `ℚ`.

## Main declarations

- `Projectivization.zeroLocus`, `Projectivization.zeroLocus_def`,
  `Projectivization.mem_zeroLocus_iff`, `Projectivization.zeroLocus_eq_complexProjectiveZeroLocus`:
  projective zero locus over arbitrary fields and exact agreement at `ℂ` with
  `TauCeti.complexProjectiveZeroLocus`.
- `Projectivization.mk_mem_zeroLocus_iff_forall_smul`, `Projectivization.mk_mem_zeroLocus_iff`,
  `Projectivization.mem_zeroLocus_iff_eval_rep`,
  `Projectivization.mk_mem_zeroLocus_iff_dehomogenize`,
  `Projectivization.mk_insertNth_mem_zeroLocus_iff`,
  `Projectivization.mem_zeroLocus_iff_eval_affineChart`: homogeneous evaluation and standard affine
  chart dehomogenization criteria.
- `Projectivization.zeroLocus_of_isEmpty_var`, `Projectivization.zeroLocus_of_isEmpty`,
  `Projectivization.zeroLocus_zero`, `Projectivization.zeroLocus_eq_empty_of_eq_C`,
  `Projectivization.zeroLocus_subset_of_forall_mem_span`,
  `Projectivization.zeroLocus_eq_of_span_eq`,
  `Projectivization.zeroLocus_subset_comp`, `Projectivization.zeroLocus_comp_of_surjective`,
  `Projectivization.zeroLocus_sumElim`,
  `Projectivization.zeroLocus_sumElim_of_forall_mem_span`, `Projectivization.zeroLocus_sigma`,
  `Projectivization.zeroLocus_pow`, `Projectivization.preimage_map_zeroLocus`: ideal and radical
  invariance, family calculus, and injective linear pullback.
- `Projectivization.exists_mem_and_notMem_zeroLocus_rat`: concrete positive and negative separation
  witness over `ℚ`.

## References

* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section ZeroLocus

variable {K ι κ : Type*} [Field K]

/-- The common projective zero locus of a family of multivariate polynomials
`p : ι → MvPolynomial κ K` over a field `K`: the set of lines `L ∈ ℙ K (κ → K)` such that every
`p i` vanishes at every vector `v ∈ L.submodule`. Requiring vanishing on the entire line makes the
definition independent of homogeneous representatives even when the polynomials are inhomogeneous.
-/
def zeroLocus (p : ι → MvPolynomial κ K) : Set (ℙ K (κ → K)) :=
  {L | ∀ i, ∀ v ∈ L.submodule, eval v (p i) = 0}

/-- Unfolding equation for `Projectivization.zeroLocus`. -/
theorem zeroLocus_def (p : ι → MvPolynomial κ K) :
    zeroLocus p = {L | ∀ i, ∀ v ∈ L.submodule, eval v (p i) = 0} := by
  rfl

/-- Membership in `Projectivization.zeroLocus` unfolds to vanishing on every vector of the
underlying line. -/
@[simp, grind =]
theorem mem_zeroLocus_iff {p : ι → MvPolynomial κ K} {L : ℙ K (κ → K)} :
    L ∈ zeroLocus p ↔ ∀ i, ∀ v ∈ L.submodule, eval v (p i) = 0 := by
  rfl

/-- Over `ℂ` with finitely many variables `Fin N`, `Projectivization.zeroLocus` agrees with
`TauCeti.complexProjectiveZeroLocus`. -/
theorem zeroLocus_eq_complexProjectiveZeroLocus {N : ℕ} (p : ι → MvPolynomial (Fin N) ℂ) :
    zeroLocus p = TauCeti.complexProjectiveZeroLocus p := by
  ext L
  simp only [mem_zeroLocus_iff, TauCeti.mem_complexProjectiveZeroLocus]

/-- The projective class of a nonzero vector `v : κ → K` lies in `zeroLocus p` if and only if
every `p i` vanishes on all scalar multiples `c • v` (`c : K`). -/
theorem mk_mem_zeroLocus_iff_forall_smul {p : ι → MvPolynomial κ K}
    (v : κ → K) (hv : v ≠ 0) :
    mk K v hv ∈ zeroLocus p ↔ ∀ i, ∀ c : K, eval (c • v) (p i) = 0 := by
  simp only [mem_zeroLocus_iff, submodule_mk, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- When every polynomial `p i` is homogeneous of degree `d i`, the projective class of a nonzero
vector `v : κ → K` lies in `zeroLocus p` if and only if every `p i` vanishes at `v`. -/
theorem mk_mem_zeroLocus_iff {p : ι → MvPolynomial κ K} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) (v : κ → K) (hv : v ≠ 0) :
    mk K v hv ∈ zeroLocus p ↔ ∀ i, eval v (p i) = 0 := by
  rw [mk_mem_zeroLocus_iff_forall_smul]
  refine forall_congr' fun i ↦ ⟨fun h ↦ by simpa using h 1, fun h c ↦ ?_⟩
  rw [(hp i).eval_smul, h, mul_zero]

/-- When every polynomial `p i` is homogeneous of degree `d i`, membership of `L` in `zeroLocus p`
is equivalent to vanishing of every `p i` at the chosen representative `L.rep`. -/
theorem mem_zeroLocus_iff_eval_rep {p : ι → MvPolynomial κ K} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) (L : ℙ K (κ → K)) :
    L ∈ zeroLocus p ↔ ∀ i, eval L.rep (p i) = 0 := by
  conv_lhs => rw [← L.mk_rep]
  exact mk_mem_zeroLocus_iff hp _ _

/-- In the `i`-th standard affine chart (`v i ≠ 0`), a homogeneous family `p` vanishes at `[v]`
if and only if every dehomogenized polynomial `TauCeti.dehomogenize i (p k)` vanishes at the
coordinate ratios `j ↦ v (i.succAbove j) / v i`. -/
theorem mk_mem_zeroLocus_iff_dehomogenize {n : ℕ}
    {p : ι → MvPolynomial (Fin (n + 1)) K} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    (v : Fin (n + 1) → K) {i : Fin (n + 1)} (hi : v i ≠ 0) :
    mk K v (Function.ne_iff.mpr ⟨i, hi⟩) ∈ zeroLocus p ↔
      ∀ k, eval (fun j ↦ v (i.succAbove j) / v i) (TauCeti.dehomogenize i (p k)) = 0 := by
  rw [mk_mem_zeroLocus_iff hp]
  refine forall_congr' fun k ↦ ?_
  rw [TauCeti.eval_dehomogenize_div i (hp k) v hi, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hi))]

/-- Under the inverse chart insertion `Fin.insertNth i 1 z`, `[i.insertNth 1 z]` lies in the zero
locus of a homogeneous family `p` if and only if `z` is a common zero of the dehomogenizations
`TauCeti.dehomogenize i (p k)`. -/
theorem mk_insertNth_mem_zeroLocus_iff {n : ℕ}
    {p : ι → MvPolynomial (Fin (n + 1)) K} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    (i : Fin (n + 1)) (z : Fin n → K) :
    mk K (i.insertNth 1 z) (Fin.insertNth_one_ne_zero i z) ∈ zeroLocus p ↔
      ∀ k, eval z (TauCeti.dehomogenize i (p k)) = 0 := by
  simp only [mk_mem_zeroLocus_iff hp, TauCeti.eval_dehomogenize]

/-- A point `L ∈ affineOpen i` lies in the zero locus of a homogeneous family `p` if and only if
its affine chart coordinates `affineChart i L` satisfy all dehomogenized equations
`TauCeti.dehomogenize i (p k) = 0`. -/
theorem mem_zeroLocus_iff_eval_affineChart {n : ℕ}
    {p : ι → MvPolynomial (Fin (n + 1)) K} {d : ι → ℕ} (hp : ∀ k, (p k).IsHomogeneous (d k))
    {i : Fin (n + 1)} {L : ℙ K (Fin (n + 1) → K)} (hL : L ∈ affineOpen i) :
    L ∈ zeroLocus p ↔
      ∀ k, eval (affineChart i L) (TauCeti.dehomogenize i (p k)) = 0 := by
  have h := mk_insertNth_mem_zeroLocus_iff hp i (affineChart i L)
  rwa [← affineChart_symm_apply,
    (affineChart i).left_inv (by rwa [affineChart_source])] at h

/-- Over an empty variable index type `κ`, `ℙ K (κ → K)` is empty, so every projective zero locus
is empty. -/
@[simp]
theorem zeroLocus_of_isEmpty_var [IsEmpty κ] (p : ι → MvPolynomial κ K) :
    zeroLocus p = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- An empty family of equations cuts out the entire projective space. -/
@[simp]
theorem zeroLocus_of_isEmpty [IsEmpty ι] (p : ι → MvPolynomial κ K) :
    zeroLocus p = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ isEmptyElim

/-- The zero polynomial family cuts out the entire projective space. -/
@[simp]
theorem zeroLocus_zero :
    zeroLocus (0 : ι → MvPolynomial κ K) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ _ ↦ by simp

/-- Any family containing a nonzero constant polynomial `C c` (`c ≠ 0`) has empty projective zero
locus, because `0 ∈ L.submodule` for every projective point `L`. -/
theorem zeroLocus_eq_empty_of_eq_C {p : ι → MvPolynomial κ K} {i : ι}
    {c : K} (hpi : p i = C c) (hc : c ≠ 0) :
    zeroLocus p = ∅ :=
  Set.eq_empty_of_forall_notMem fun L hL ↦ hc <| by
    simpa [hpi] using hL i 0 (Submodule.zero_mem _)

/-- If every polynomial `q j` lies in the ideal spanned by the range of `p`, then `zeroLocus p` is
contained in `zeroLocus q`. -/
theorem zeroLocus_subset_of_forall_mem_span {ι' : Type*}
    {p : ι → MvPolynomial κ K} {q : ι' → MvPolynomial κ K}
    (h : ∀ j, q j ∈ Ideal.span (Set.range p)) :
    zeroLocus p ⊆ zeroLocus q := by
  intro L hL j v hv
  have hker : Ideal.span (Set.range p) ≤ RingHom.ker (eval v) :=
    Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ hL i v hv
  exact hker (h j)

/-- Two families generating the same polynomial ideal have the same projective zero locus. -/
theorem zeroLocus_eq_of_span_eq {ι' : Type*}
    {p : ι → MvPolynomial κ K} {q : ι' → MvPolynomial κ K}
    (h : Ideal.span (Set.range p) = Ideal.span (Set.range q)) :
    zeroLocus p = zeroLocus q :=
  (zeroLocus_subset_of_forall_mem_span fun j ↦
      h ▸ Ideal.subset_span (Set.mem_range_self j)).antisymm
    (zeroLocus_subset_of_forall_mem_span fun i ↦
      h ▸ Ideal.subset_span (Set.mem_range_self i))

/-- Reindexing or passing to a subfamily along `e : ι' → ι` enlarges the projective zero locus. -/
theorem zeroLocus_subset_comp {ι' : Type*} (p : ι → MvPolynomial κ K) (e : ι' → ι) :
    zeroLocus p ⊆ zeroLocus (p ∘ e) :=
  fun _ hL j ↦ hL (e j)

/-- Reindexing a polynomial family along a surjective map leaves its projective zero locus
unchanged. -/
theorem zeroLocus_comp_of_surjective {ι' : Type*}
    (p : ι → MvPolynomial κ K) {e : ι' → ι} (he : Function.Surjective e) :
    zeroLocus (p ∘ e) = zeroLocus p :=
  zeroLocus_eq_of_span_eq <| by rw [Set.range_comp, he.range_eq, Set.image_univ]

/-- Taking the disjoint union `Sum.elim p q` of two polynomial families intersects their
projective zero loci. -/
@[simp]
theorem zeroLocus_sumElim {ι' : Type*} (p : ι → MvPolynomial κ K)
    (q : ι' → MvPolynomial κ K) :
    zeroLocus (Sum.elim p q) = zeroLocus p ∩ zeroLocus q := by
  ext L
  simp [Sum.forall]

/-- Adjoining redundant equations from the ideal spanned by `p` leaves `zeroLocus p` unchanged. -/
theorem zeroLocus_sumElim_of_forall_mem_span {ι' : Type*}
    (p : ι → MvPolynomial κ K) {q : ι' → MvPolynomial κ K}
    (h : ∀ j, q j ∈ Ideal.span (Set.range p)) :
    zeroLocus (Sum.elim p q) = zeroLocus p := by
  rw [zeroLocus_sumElim, Set.inter_eq_left]
  exact zeroLocus_subset_of_forall_mem_span h

/-- An indexed sigma-family of polynomial families cuts out the intersection of the individual
projective zero loci. -/
theorem zeroLocus_sigma {ι' : Type*} {fam : ι' → Type*}
    (p : (k : ι') → fam k → MvPolynomial κ K) :
    zeroLocus (fun x : Σ k, fam k ↦ p x.1 x.2) = ⋂ k, zeroLocus (p k) := by
  ext L
  simp [Sigma.forall]

/-- Raising each polynomial `p i` to a nonzero power `k i ≠ 0` preserves the projective zero
locus. -/
theorem zeroLocus_pow (p : ι → MvPolynomial κ K) {k : ι → ℕ}
    (hk : ∀ i, k i ≠ 0) :
    zeroLocus (fun i ↦ p i ^ k i) = zeroLocus p := by
  ext L
  simp [hk]

/-- Pulling back a polynomial family `q : ι → MvPolynomial (Fin M) K` along an injective linear map
`f : (Fin N → K) →ₗ[K] (Fin M → K)` via `LinearMap.toMatrix'` computes the preimage of
`zeroLocus q` under `Projectivization.map f hf`. -/
theorem preimage_map_zeroLocus {N M : ℕ} (f : (Fin N → K) →ₗ[K] Fin M → K)
    (hf : Function.Injective f) (q : ι → MvPolynomial (Fin M) K) :
    map f hf ⁻¹' zeroLocus q =
      zeroLocus fun i ↦ aeval (LinearMap.toMatrix' f).toMvPolynomial (q i) := by
  ext L
  have hpull (v : Fin N → K) (i : ι) :
      eval v (aeval (LinearMap.toMatrix' f).toMvPolynomial (q i)) = eval (f v) (q i) := by
    simpa only [aeval_eq_eval, Matrix.toMvPolynomial_eval_eq_apply,
      LinearMap.toMatrix'_mulVec] using
      comp_aeval_apply (LinearMap.toMatrix' f).toMvPolynomial (aeval v) (q i)
  simp only [Set.mem_preimage, mem_zeroLocus_iff, submodule_map,
    Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hpull]

end ZeroLocus

section RationalWitness

/-- Concrete non-vacuity and non-triviality witness for `Projectivization.zeroLocus` in
`ℙ ℚ (Fin 2 → ℚ)`: the homogeneous linear form `X 0 - X 1` vanishes at `[1 : 1]` and does not
vanish at `[1 : 0]`. -/
theorem exists_mem_and_notMem_zeroLocus_rat :
    ∃ (p : Unit → MvPolynomial (Fin 2) ℚ) (q₁ q₂ : ℙ ℚ (Fin 2 → ℚ)),
      (∀ u, (p u).IsHomogeneous 1) ∧ q₁ ∈ zeroLocus p ∧ q₂ ∉ zeroLocus p := by
  let p : Unit → MvPolynomial (Fin 2) ℚ := fun _ ↦ X 0 - X 1
  have hp : ∀ u : Unit, (p u).IsHomogeneous 1 := fun _ ↦
    (isHomogeneous_X ℚ (0 : Fin 2)).sub (isHomogeneous_X ℚ (1 : Fin 2))
  have hv₁ : (![1, 1] : Fin 2 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv₂ : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  refine ⟨p, mk ℚ ![1, 1] hv₁, mk ℚ ![1, 0] hv₂, hp, ?_, ?_⟩
  · rw [mk_mem_zeroLocus_iff hp]
    intro _
    simp [p]
  · rw [mk_mem_zeroLocus_iff hp]
    intro h
    have h0 := h ()
    simp [p] at h0

end RationalWitness

end Projectivization
