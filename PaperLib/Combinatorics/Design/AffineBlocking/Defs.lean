module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine Lines, Codimension-`d` Subspaces, and Blocking Numbers

Foundational definitions and structural characterizations for affine lines, codimension-`d`
affine subspaces, affine hyperplanes, `d`-blocking sets, and minimum blocking numbers over finite
fields and prime powers.

## Main definitions

- `PaperLib.AffineBlocking.IsAffineLine`: `1`-dimensional nonempty affine subspaces of a vector
  space.
- `PaperLib.AffineBlocking.affineLineParam`: the parametric affine line `{a + t • v | t : K}`.
- `PaperLib.AffineBlocking.IsCodimAffineSubspace`: nonempty affine subspaces of codimension `d` in
  a finite-dimensional vector space.
- `PaperLib.AffineBlocking.affineHyperplane`: the affine hyperplane
  `{x : Fin n → K | ∑ i, a i * x i = c}`.
- `PaperLib.AffineBlocking.IsBlockingSet`: subsets meeting every codimension-`d` affine subspace.
- `PaperLib.AffineBlocking.affineBlockingNumber`: minimum cardinality `a_d(n, F)` of a
  `d`-blocking set in `Fin n → F`.
- `PaperLib.AffineBlocking.affineBlockingNumberPrimePow`: prime-power blocking number `a_d(n, q)`
  of `AG(n, q)` defined via `GaloisField`.

## Main results

- `PaperLib.AffineBlocking.isAffineLine_iff_exists_affineLineParam`,
  `PaperLib.AffineBlocking.isAffineLine_iff_exists_param`,
  `PaperLib.AffineBlocking.AffineEquiv.isAffineLine_map_iff`: parametric characterizations and
  affine equivalence invariance of affine lines.
- `PaperLib.AffineBlocking.isCodimAffineSubspace_sub_one_iff_isAffineLine_of_pos`,
  `PaperLib.AffineBlocking.isCodimAffineSubspace_sub_one_iff_isAffineLine`,
  `PaperLib.AffineBlocking.isCodimAffineSubspace_one_iff_exists_affineHyperplane`,
  `PaperLib.AffineBlocking.AffineEquiv.isCodimAffineSubspace_map_iff`: line and hyperplane
  characterizations of codimension and affine equivalence invariance.
- `PaperLib.AffineBlocking.isBlockingSet_one_fin_iff`,
  `PaperLib.AffineBlocking.AffineEquiv.isBlockingSet_image_iff`,
  `PaperLib.AffineBlocking.isBlockingSet_image_add_right_iff`: hyperplane characterization of
  `1`-blocking sets and invariance under affine equivalences and translations.
- `PaperLib.AffineBlocking.affineBlockingNumber_spec`,
  `PaperLib.AffineBlocking.RingEquiv.affineBlockingNumber_eq`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_eq_of_card_eq`,
  `PaperLib.AffineBlocking.affineBlockingNumberPrimePow_prime`: attainment, field-isomorphism
  invariance, and prime-power invariance of `a_d(n, F)` and `a_d(n, q)`.

## References

- R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A,
  1977, `doi:10.1016/0097-3165(77)90001-2`.
- A. E. Brouwer and A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory
  Ser. A, 1978, `doi:10.1016/0097-3165(78)90013-4`.
- N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput., 1999,
  `doi:10.1017/s0963548398003411`.
- S. Ball, *Finite Geometry and Combinatorial Applications*, Cambridge Univ. Press, 2015,
  `doi:10.1017/cbo9781316257449`.
- J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, Oxford Univ. Press, 1998,
  `doi:10.1093/oso/9780198502951.001.0001`.
- P. Dembowski, *Finite Geometries*, Springer, 1968, `doi:10.1007/978-3-642-62012-6`.
* Benedek Kovács, *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*,
  arXiv:2605.23437 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace PaperLib.AffineBlocking

/-! ### 1. Affine lines, codimension-`d` affine subspaces, and affine hyperplanes -/

section AffineLines

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (K) in
/-- An affine subspace `L : AffineSubspace K V` is an affine line over `K` if it is nonempty and
its direction submodule has `K`-dimension `1`. -/
@[expose]
def IsAffineLine (L : AffineSubspace K V) : Prop :=
  (L : Set V).Nonempty ∧ Module.finrank K L.direction = 1

variable (K) in
/-- Definitional unfolding of `PaperLib.AffineBlocking.IsAffineLine`. -/
theorem isAffineLine_def (L : AffineSubspace K V) :
    IsAffineLine K L = ((L : Set V).Nonempty ∧ Module.finrank K L.direction = 1) :=
  rfl

/-- Logical characterization of `PaperLib.AffineBlocking.IsAffineLine`. -/
@[simp, grind =]
theorem isAffineLine_iff {L : AffineSubspace K V} :
    IsAffineLine K L ↔ (L : Set V).Nonempty ∧ Module.finrank K L.direction = 1 :=
  Iff.rfl

/-- Every affine line is nonempty as a set of vectors. -/
theorem IsAffineLine.nonempty {L : AffineSubspace K V} (hL : IsAffineLine K L) :
    (L : Set V).Nonempty :=
  hL.1

/-- Every affine line has a `1`-dimensional direction submodule. -/
theorem IsAffineLine.finrank_direction {L : AffineSubspace K V} (hL : IsAffineLine K L) :
    Module.finrank K L.direction = 1 :=
  hL.2

/-- Every affine line is distinct from the empty affine subspace `⊥`. -/
theorem IsAffineLine.ne_bot {L : AffineSubspace K V} (hL : IsAffineLine K L) : L ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot L).mp hL.nonempty

/-- Two affine lines are parallel if and only if they have the same direction submodule. -/
theorem IsAffineLine.parallel_iff_direction_eq {L₁ L₂ : AffineSubspace K V}
    (h₁ : IsAffineLine K L₁) (h₂ : IsAffineLine K L₂) :
    L₁ ∥ L₂ ↔ L₁.direction = L₂.direction := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact and_iff_left ⟨fun h ↦ absurd h h₁.ne_bot, fun h ↦ absurd h h₂.ne_bot⟩

variable (K) in
/-- The parametric affine subspace `{a + t • v | t : K}` with base point `a` and direction
generator `v`. -/
@[expose]
def affineLineParam (a v : V) : AffineSubspace K V :=
  AffineSubspace.mk' a (Submodule.span K {v})

variable (K) in
/-- Definitional unfolding of `PaperLib.AffineBlocking.affineLineParam`. -/
theorem affineLineParam_def (a v : V) :
    affineLineParam K a v = AffineSubspace.mk' a (Submodule.span K {v}) :=
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.affineLineParam`. -/
@[grind =]
theorem mem_affineLineParam_iff (a v x : V) :
    x ∈ affineLineParam K a v ↔ ∃ t : K, x = a + t • v := by
  rw [affineLineParam_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
  · rw [← sub_eq_iff_eq_add', ht]
  · rw [ht, add_sub_cancel_left]

variable (K) in
/-- Point-set description of `PaperLib.AffineBlocking.affineLineParam`. -/
theorem coe_affineLineParam (a v : V) :
    (affineLineParam K a v : Set V) = {x : V | ∃ t : K, x = a + t • v} := by
  ext x
  exact mem_affineLineParam_iff a v x

/-- The base point `a` belongs to `affineLineParam K a v`. -/
theorem self_mem_affineLineParam (a v : V) : a ∈ affineLineParam K a v :=
  (mem_affineLineParam_iff a v a).mpr ⟨0, by simp⟩

/-- Every point `a + t • v` belongs to `affineLineParam K a v`. -/
theorem add_smul_mem_affineLineParam (a v : V) (t : K) :
    a + t • v ∈ affineLineParam K a v :=
  (mem_affineLineParam_iff a v _).mpr ⟨t, rfl⟩

/-- The direction submodule of `affineLineParam K a v` is `Submodule.span K {v}`. -/
@[simp]
theorem direction_affineLineParam (a v : V) :
    (affineLineParam K a v).direction = Submodule.span K {v} :=
  AffineSubspace.direction_mk' a (Submodule.span K {v})

/-- For any `a : V` and nonzero `v : V`, `affineLineParam K a v` is an affine line. -/
theorem isAffineLine_affineLineParam {a v : V} (hv : v ≠ 0) :
    IsAffineLine K (affineLineParam K a v) :=
  ⟨⟨a, self_mem_affineLineParam a v⟩, by
    rw [direction_affineLineParam, finrank_span_singleton hv]⟩

/-- Every affine line equals `affineLineParam K a v` for some `a : V` and nonzero `v : V`. -/
theorem IsAffineLine.exists_eq_affineLineParam {L : AffineSubspace K V} (hL : IsAffineLine K L) :
    ∃ a v : V, v ≠ 0 ∧ L = affineLineParam K a v := by
  obtain ⟨a, ha⟩ := hL.nonempty
  obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp hL.finrank_direction
  have hv : v ≠ 0 := Subtype.coe_ne_coe.mpr hv₀
  have hdir : L.direction = Submodule.span K {v} := by
    ext x
    rw [Submodule.mem_span_singleton]
    exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ L.direction.smul_mem c hv_mem⟩
  refine ⟨a, v, hv, AffineSubspace.ext_of_direction_eq ?_ ⟨a, ha, self_mem_affineLineParam a v⟩⟩
  rw [direction_affineLineParam, hdir]

/-- Characterization of affine lines via `PaperLib.AffineBlocking.affineLineParam`. -/
theorem isAffineLine_iff_exists_affineLineParam {L : AffineSubspace K V} :
    IsAffineLine K L ↔ ∃ a v : V, v ≠ 0 ∧ L = affineLineParam K a v :=
  ⟨IsAffineLine.exists_eq_affineLineParam,
    fun ⟨_, _, hv, hL⟩ ↦ hL ▸ isAffineLine_affineLineParam hv⟩

/-- Parametric characterization of affine lines: `L` is an affine line over `K` if and only if
its underlying point set has the form `{a + t • v | t : K}` with `v ≠ 0`. -/
theorem isAffineLine_iff_exists_param {L : AffineSubspace K V} :
    IsAffineLine K L ↔ ∃ a v : V, v ≠ 0 ∧ (L : Set V) = {x : V | ∃ t : K, x = a + t • v} := by
  rw [isAffineLine_iff_exists_affineLineParam]
  refine ⟨fun ⟨a, v, hv, hL⟩ ↦ ⟨a, v, hv, by rw [hL, coe_affineLineParam]⟩,
    fun ⟨a, v, hv, hset⟩ ↦ ⟨a, v, hv, SetLike.coe_injective (by rw [hset, coe_affineLineParam])⟩⟩

/-- Every affine line contains at least two distinct points. -/
theorem IsAffineLine.exists_ne_mem {L : AffineSubspace K V} (hL : IsAffineLine K L) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y := by
  obtain ⟨a, v, hv, rfl⟩ := hL.exists_eq_affineLineParam
  refine ⟨a, self_mem_affineLineParam a v, a + (1 : K) • v, add_smul_mem_affineLineParam a v 1, ?_⟩
  simp [hv]

/-- Mapping an affine subspace under an injective affine map preserves `IsAffineLine`. -/
theorem IsAffineLine.map_affineMap {L : AffineSubspace K V} (hL : IsAffineLine K L)
    {f : V →ᵃ[K] W} (hf : Function.Injective f) :
    IsAffineLine K (L.map f) := by
  rw [isAffineLine_iff_exists_param] at hL ⊢
  obtain ⟨a, v, hv, hset⟩ := hL
  have hlin : Function.Injective f.linear := f.linear_injective_iff.mpr hf
  have hfv : f.linear v ≠ 0 := by
    intro h0
    exact hv (hlin (by rw [h0, map_zero]))
  refine ⟨f a, f.linear v, hfv, ?_⟩
  ext y
  rw [AffineSubspace.coe_map, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hset] at hx
    obtain ⟨t, rfl⟩ := hx
    refine ⟨t, ?_⟩
    have hmap := f.map_vadd a (t • v)
    simpa [vadd_eq_add, add_comm] using hmap
  · rintro ⟨t, rfl⟩
    refine ⟨a + t • v, ?_, ?_⟩
    · rw [hset]
      exact ⟨t, rfl⟩
    · have hmap := f.map_vadd a (t • v)
      simpa [vadd_eq_add, add_comm] using hmap

/-- An affine equivalence preserves `IsAffineLine`. -/
theorem AffineEquiv.isAffineLine_map_iff (e : V ≃ᵃ[K] W) {L : AffineSubspace K V} :
    IsAffineLine K (L.map e.toAffineMap) ↔ IsAffineLine K L := by
  rw [isAffineLine_iff, isAffineLine_iff, AffineSubspace.coe_map, Set.image_nonempty,
    AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap, LinearEquiv.finrank_map_eq]

end AffineLines

section CodimAndHyperplanes

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
/-- A nonempty affine subspace `L : AffineSubspace K V` of a finite-dimensional `K`-vector space
`V` has codimension `d` if `finrank K L.direction + d = finrank K V`. -/
@[expose]
def IsCodimAffineSubspace [FiniteDimensional K V] (d : ℕ) (L : AffineSubspace K V) : Prop :=
  let _ := ‹FiniteDimensional K V›
  (L : Set V).Nonempty ∧ Module.finrank K L.direction + d = Module.finrank K V

variable (K) in
/-- Definitional unfolding of `PaperLib.AffineBlocking.IsCodimAffineSubspace`. -/
theorem isCodimAffineSubspace_def [FiniteDimensional K V] (d : ℕ) (L : AffineSubspace K V) :
    IsCodimAffineSubspace K d L =
      ((L : Set V).Nonempty ∧ Module.finrank K L.direction + d = Module.finrank K V) :=
  rfl

/-- Logical characterization of `PaperLib.AffineBlocking.IsCodimAffineSubspace`. -/
@[simp, grind =]
theorem isCodimAffineSubspace_iff [FiniteDimensional K V] {d : ℕ} {L : AffineSubspace K V} :
    IsCodimAffineSubspace K d L ↔
      (L : Set V).Nonempty ∧ Module.finrank K L.direction + d = Module.finrank K V :=
  Iff.rfl

/-- Every codimension-`d` affine subspace is nonempty. -/
theorem IsCodimAffineSubspace.nonempty [FiniteDimensional K V] {d : ℕ} {L : AffineSubspace K V}
    (hL : IsCodimAffineSubspace K d L) : (L : Set V).Nonempty :=
  hL.1

/-- If `L` has codimension `d`, then `d ≤ finrank K V`. -/
theorem IsCodimAffineSubspace.le_finrank [FiniteDimensional K V] {d : ℕ} {L : AffineSubspace K V}
    (hL : IsCodimAffineSubspace K d L) : d ≤ Module.finrank K V := by
  have h := hL.2
  omega

/-- If `L` has codimension `d`, its direction has dimension `finrank K V - d`. -/
theorem IsCodimAffineSubspace.finrank_direction [FiniteDimensional K V] {d : ℕ}
    {L : AffineSubspace K V} (hL : IsCodimAffineSubspace K d L) :
    Module.finrank K L.direction = Module.finrank K V - d := by
  have h := hL.2
  omega

/-- An affine subspace has codimension `0` if and only if it is the whole space `⊤`. -/
theorem isCodimAffineSubspace_zero_iff [FiniteDimensional K V] {L : AffineSubspace K V} :
    IsCodimAffineSubspace K 0 L ↔ L = ⊤ := by
  rw [isCodimAffineSubspace_iff, add_zero]
  refine ⟨fun ⟨hne, hdim⟩ ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hne
    have hdir : L.direction = ⊤ := Submodule.eq_top_of_finrank_eq hdim
    rw [← AffineSubspace.mk'_eq hp, hdir]
    ext x
    simp
  · subst htop
    exact ⟨⟨0, AffineSubspace.mem_top K V 0⟩, by rw [AffineSubspace.direction_top, finrank_top]⟩

/-- An affine subspace has codimension `finrank K V` if and only if its point set is a singleton. -/
theorem isCodimAffineSubspace_finrank_iff [FiniteDimensional K V] {L : AffineSubspace K V} :
    IsCodimAffineSubspace K (Module.finrank K V) L ↔ ∃ x : V, (L : Set V) = {x} := by
  rw [isCodimAffineSubspace_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, hdim⟩
    have hzero : Module.finrank K L.direction = 0 := by omega
    have hbot : L.direction = ⊥ := Submodule.finrank_eq_zero.mp hzero
    refine ⟨x, ?_⟩
    rw [← AffineSubspace.mk'_eq hx, hbot]
    ext y
    simp [sub_eq_zero]
  · rintro ⟨x, hx⟩
    have hmk : L = AffineSubspace.mk' x ⊥ := by
      apply SetLike.coe_injective
      rw [hx]
      ext y
      simp [sub_eq_zero]
    rw [hmk, AffineSubspace.direction_mk']
    exact ⟨⟨x, by simp⟩, by simp⟩

/-- In a finite-dimensional `K`-vector space of positive dimension, codimension `finrank K V - 1`
coincides with `IsAffineLine`. -/
theorem isCodimAffineSubspace_sub_one_iff_isAffineLine_of_pos [FiniteDimensional K V]
    (hV : 1 ≤ Module.finrank K V) {L : AffineSubspace K V} :
    IsCodimAffineSubspace K (Module.finrank K V - 1) L ↔ IsAffineLine K L := by
  rw [isCodimAffineSubspace_iff, isAffineLine_iff]
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- For every `d ≤ finrank K V`, there exists a codimension-`d` affine subspace of `V`. -/
theorem exists_isCodimAffineSubspace [FiniteDimensional K V] {d : ℕ}
    (hd : d ≤ Module.finrank K V) :
    ∃ L : AffineSubspace K V, IsCodimAffineSubspace K d L := by
  obtain ⟨f, hf⟩ :=
    exists_linearIndependent_of_le_finrank (R := K) (M := V) (Nat.sub_le (Module.finrank K V) d)
  refine ⟨AffineSubspace.mk' 0 (Submodule.span K (Set.range f)),
    AffineSubspace.mk'_nonempty 0 _, ?_⟩
  rw [AffineSubspace.direction_mk', finrank_span_eq_card hf, Fintype.card_fin]
  omega

/-- On `Fin n → K`, an affine subspace has codimension `d` iff it is nonempty and
`finrank K L.direction + d = n`. -/
theorem isCodimAffineSubspace_fin_iff {n d : ℕ} {L : AffineSubspace K (Fin n → K)} :
    IsCodimAffineSubspace K d L ↔
      (L : Set (Fin n → K)).Nonempty ∧ Module.finrank K L.direction + d = n := by
  rw [isCodimAffineSubspace_iff, Module.finrank_fin_fun]

/-- On `Fin n → K` with `1 ≤ n`, codimension `n - 1` coincides with `IsAffineLine`. -/
theorem isCodimAffineSubspace_sub_one_iff_isAffineLine {n : ℕ} (hn : 1 ≤ n)
    {L : AffineSubspace K (Fin n → K)} :
    IsCodimAffineSubspace K (n - 1) L ↔ IsAffineLine K L := by
  rw [isCodimAffineSubspace_fin_iff, isAffineLine_iff]
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- In any `2`-dimensional `K`-vector space, codimension `1` coincides with `IsAffineLine`. -/
theorem isCodimAffineSubspace_one_iff_isAffineLine_of_finrank_two [FiniteDimensional K V]
    (hV : Module.finrank K V = 2) {L : AffineSubspace K V} :
    IsCodimAffineSubspace K 1 L ↔ IsAffineLine K L := by
  have hpos : 1 ≤ Module.finrank K V := by omega
  have hsub : Module.finrank K V - 1 = 1 := by omega
  rw [← hsub]
  exact isCodimAffineSubspace_sub_one_iff_isAffineLine_of_pos hpos

/-- On `Fin 2 → K`, codimension `1` coincides with `IsAffineLine`. -/
theorem isCodimAffineSubspace_one_fin_two_iff_isAffineLine
    {L : AffineSubspace K (Fin 2 → K)} :
    IsCodimAffineSubspace K 1 L ↔ IsAffineLine K L :=
  isCodimAffineSubspace_one_iff_isAffineLine_of_finrank_two (by simp)

/-- On `K × K`, codimension `1` coincides with `IsAffineLine`. -/
theorem isCodimAffineSubspace_one_prod_iff_isAffineLine
    {L : AffineSubspace K (K × K)} :
    IsCodimAffineSubspace K 1 L ↔ IsAffineLine K L :=
  isCodimAffineSubspace_one_iff_isAffineLine_of_finrank_two (by simp)

private def dotLinear {n : ℕ} (a : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- The affine subspace `{x : Fin n → K | ∑ i, a i * x i = c}` cut out by a linear equation.
When `a ≠ 0`, this is an affine hyperplane (codimension `1`). -/
@[expose]
def affineHyperplane {n : ℕ} (a : Fin n → K) (c : K) : AffineSubspace K (Fin n → K) where
  carrier := {x : Fin n → K | ∑ i, a i * x i = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change ∑ i, a i * (t * (p₁ i - p₂ i) + p₃ i) = c
    have hlin :
        (∑ i, a i * (t * (p₁ i - p₂ i) + p₃ i)) =
          t * ((∑ i, a i * p₁ i) - ∑ i, a i * p₂ i) + ∑ i, a i * p₃ i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlin, hp₁, hp₂, hp₃, sub_self, mul_zero, zero_add]

/-- Definitional unfolding of `PaperLib.AffineBlocking.affineHyperplane` on point sets. -/
theorem coe_affineHyperplane {n : ℕ} (a : Fin n → K) (c : K) :
    (affineHyperplane a c : Set (Fin n → K)) = {x : Fin n → K | ∑ i, a i * x i = c} :=
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.affineHyperplane`. -/
@[simp, grind =]
theorem mem_affineHyperplane_iff {n : ℕ} (a : Fin n → K) (c : K) (x : Fin n → K) :
    x ∈ affineHyperplane a c ↔ ∑ i, a i * x i = c :=
  Iff.rfl

private theorem affineHyperplane_eq_mk' {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) (c : K) :
    ∃ p₀ : Fin n → K, p₀ ∈ affineHyperplane a c ∧
      affineHyperplane a c = AffineSubspace.mk' p₀ (LinearMap.ker (dotLinear a)) := by
  classical
  have ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  let p₀ : Fin n → K := Pi.single i₀ (c / a i₀)
  have hp₀ : p₀ ∈ affineHyperplane a c := by
    rw [mem_affineHyperplane_iff]
    rw [Finset.sum_eq_single i₀]
    · simp [p₀, mul_div_cancel₀ _ hi₀]
    · intro j _ hj
      simp [p₀, hj]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  refine ⟨p₀, hp₀, ?_⟩
  apply SetLike.coe_injective
  ext x
  rw [SetLike.mem_coe, mem_affineHyperplane_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, LinearMap.mem_ker]
  change (∑ i, a i * x i = c) ↔ dotLinear a (x - p₀) = 0
  rw [map_sub, sub_eq_zero]
  have hp₀' : dotLinear a p₀ = c := hp₀
  rw [hp₀']
  rfl

/-- For `a ≠ 0`, the direction of `affineHyperplane a c` is `{v | ∑ i, a i * v i = 0}`. -/
theorem direction_affineHyperplane {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) (c : K) :
    ((affineHyperplane a c).direction : Set (Fin n → K)) =
      {v : Fin n → K | ∑ i, a i * v i = 0} := by
  obtain ⟨p₀, _, hmk⟩ := affineHyperplane_eq_mk' ha c
  rw [hmk, AffineSubspace.direction_mk']
  rfl

/-- Membership characterization for the direction of `affineHyperplane a c` when `a ≠ 0`. -/
@[simp]
theorem mem_direction_affineHyperplane_iff {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) (c : K)
    (v : Fin n → K) :
    v ∈ (affineHyperplane a c).direction ↔ ∑ i, a i * v i = 0 := by
  rw [← SetLike.mem_coe, direction_affineHyperplane ha c]
  rfl

/-- Every `affineHyperplane a c` with `a ≠ 0` is a codimension-`1` affine subspace of
`Fin n → K`. -/
theorem isCodimAffineSubspace_one_affineHyperplane {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) (c : K) :
    IsCodimAffineSubspace K 1 (affineHyperplane a c) := by
  classical
  obtain ⟨p₀, hp₀, hmk⟩ := affineHyperplane_eq_mk' ha c
  rw [isCodimAffineSubspace_fin_iff]
  refine ⟨⟨p₀, hp₀⟩, ?_⟩
  rw [hmk, AffineSubspace.direction_mk']
  have ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have hsurj : Function.Surjective (dotLinear a) := fun y ↦ by
    let x : Fin n → K := Pi.single i₀ (y / a i₀)
    refine ⟨x, ?_⟩
    change ∑ i, a i * x i = y
    rw [Finset.sum_eq_single i₀]
    · simp [x, mul_div_cancel₀ _ hi₀]
    · intro j _ hj
      simp [x, hj]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hrange : LinearMap.range (dotLinear a) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLinear a)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- An affine subspace `L` of `Fin n → K` has codimension `1` if and only if `L` is an affine
hyperplane `affineHyperplane a c` for some nonzero normal vector `a : Fin n → K` and `c : K`. -/
theorem isCodimAffineSubspace_one_iff_exists_affineHyperplane {n : ℕ}
    {L : AffineSubspace K (Fin n → K)} :
    IsCodimAffineSubspace K 1 L ↔
      ∃ a : Fin n → K, a ≠ 0 ∧ ∃ c : K, L = affineHyperplane a c := by
  refine ⟨fun hL ↦ ?_, fun ⟨a, ha, c, hEq⟩ ↦ hEq ▸ isCodimAffineSubspace_one_affineHyperplane ha c⟩
  classical
  rw [isCodimAffineSubspace_fin_iff] at hL
  obtain ⟨⟨p₀, hp₀⟩, hdim⟩ := hL
  have hquot : Module.finrank K ((Fin n → K) ⧸ L.direction) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank L.direction
    rw [Module.finrank_fin_fun] at hq
    omega
  let e : ((Fin n → K) ⧸ L.direction) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot, Module.finrank_self])
  let ψ : (Fin n → K) →ₗ[K] K := e.toLinearMap.comp (Submodule.mkQ L.direction)
  have hker : LinearMap.ker ψ = L.direction := by
    ext v
    simp [ψ]
  let a : Fin n → K := fun i ↦ ψ (Pi.single i 1)
  have hψ_eq : ∀ x : Fin n → K, ψ x = ∑ i, a i * x i := fun x ↦ by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have ha : a ≠ 0 := by
    intro ha0
    have hsurj : Function.Surjective ψ := e.surjective.comp (Submodule.mkQ_surjective L.direction)
    obtain ⟨x, hx⟩ := hsurj 1
    rw [hψ_eq x, ha0] at hx
    simp at hx
  refine ⟨a, ha, ψ p₀, ?_⟩
  apply SetLike.coe_injective
  rw [← AffineSubspace.mk'_eq hp₀]
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← hker, LinearMap.mem_ker, map_sub,
    sub_eq_zero, hψ_eq x, SetLike.mem_coe, mem_affineHyperplane_iff]

end CodimAndHyperplanes

/-! ### 2. Blocking sets and minimum blocking numbers -/

section BlockingSets

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

variable (K) in
/-- A subset `B : Set V` of a finite-dimensional `K`-vector space `V` is a `d`-blocking set if it
intersects every codimension-`d` affine subspace of `V` in at least one point. -/
@[expose]
def IsBlockingSet (d : ℕ) (B : Set V) : Prop :=
  ∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L → ∃ x ∈ B, x ∈ L

variable (K) in
/-- Definitional unfolding of `PaperLib.AffineBlocking.IsBlockingSet`. -/
theorem isBlockingSet_def (d : ℕ) (B : Set V) :
    IsBlockingSet K d B =
      (∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L → ∃ x ∈ B, x ∈ L) :=
  rfl

/-- Logical characterization of `PaperLib.AffineBlocking.IsBlockingSet`. -/
@[grind =]
theorem isBlockingSet_iff {d : ℕ} {B : Set V} :
    IsBlockingSet K d B ↔
      ∀ L : AffineSubspace K V, IsCodimAffineSubspace K d L → ∃ x ∈ B, x ∈ L :=
  Iff.rfl

/-- Monotonicity of `IsBlockingSet` with respect to set inclusion. -/
theorem IsBlockingSet.mono {d : ℕ} {B₁ B₂ : Set V} (h : IsBlockingSet K d B₁) (hsub : B₁ ⊆ B₂) :
    IsBlockingSet K d B₂ :=
  fun L hL ↦ let ⟨x, hxB, hxL⟩ := h L hL; ⟨x, hsub hxB, hxL⟩

variable (K) in
/-- The whole space `Set.univ` is unconditionally a `d`-blocking set for every `d : ℕ`. -/
theorem isBlockingSet_univ (d : ℕ) : IsBlockingSet K d (Set.univ : Set V) :=
  fun _ hL ↦ let ⟨x, hx⟩ := hL.nonempty; ⟨x, Set.mem_univ x, hx⟩

/-- When `d ≤ finrank K V`, every `d`-blocking set of `V` is nonempty. -/
theorem IsBlockingSet.nonempty {d : ℕ} (hd : d ≤ Module.finrank K V) {B : Set V}
    (hB : IsBlockingSet K d B) : B.Nonempty := by
  obtain ⟨L, hL⟩ := exists_isCodimAffineSubspace (K := K) (V := V) hd
  obtain ⟨x, hxB, _⟩ := hB L hL
  exact ⟨x, hxB⟩

/-- When `d ≤ finrank K V`, the empty set is not a `d`-blocking set. -/
theorem not_isBlockingSet_empty {d : ℕ} (hd : d ≤ Module.finrank K V) :
    ¬ IsBlockingSet K d (∅ : Set V) :=
  fun h ↦ (h.nonempty hd).ne_empty rfl

/-- On `Fin n → K`, a set `B` is a `1`-blocking set if and only if it meets every affine
hyperplane `{x | ∑ i, a i * x i = c}` with `a ≠ 0`. -/
theorem isBlockingSet_one_fin_iff {n : ℕ} {B : Set (Fin n → K)} :
    IsBlockingSet K 1 B ↔
      ∀ a : Fin n → K, a ≠ 0 → ∀ c : K, ∃ x ∈ B, ∑ i, a i * x i = c := by
  rw [isBlockingSet_iff]
  constructor
  · intro hB a ha c
    obtain ⟨x, hxB, hxL⟩ :=
      hB (affineHyperplane a c) (isCodimAffineSubspace_one_affineHyperplane ha c)
    exact ⟨x, hxB, (mem_affineHyperplane_iff a c x).mp hxL⟩
  · intro h L hL
    obtain ⟨a, ha, c, rfl⟩ := isCodimAffineSubspace_one_iff_exists_affineHyperplane.mp hL
    obtain ⟨x, hxB, hxc⟩ := h a ha c
    exact ⟨x, hxB, (mem_affineHyperplane_iff a c x).mpr hxc⟩

/-- An affine equivalence preserves `IsCodimAffineSubspace`. -/
theorem AffineEquiv.isCodimAffineSubspace_map_iff (e : V ≃ᵃ[K] W) {d : ℕ}
    {L : AffineSubspace K V} :
    IsCodimAffineSubspace K d (L.map e.toAffineMap) ↔ IsCodimAffineSubspace K d L := by
  rw [isCodimAffineSubspace_iff, isCodimAffineSubspace_iff, AffineSubspace.coe_map,
    Set.image_nonempty, AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap,
    LinearEquiv.finrank_map_eq, e.linear.finrank_eq]

/-- An affine equivalence preserves `IsBlockingSet` on image sets. -/
theorem AffineEquiv.isBlockingSet_image_iff (e : V ≃ᵃ[K] W) {d : ℕ} {B : Set V} :
    IsBlockingSet K d (e '' B) ↔ IsBlockingSet K d B := by
  rw [isBlockingSet_iff, isBlockingSet_iff]
  constructor
  · intro h L hL
    have hmap : IsCodimAffineSubspace K d (L.map e.toAffineMap) :=
      (AffineEquiv.isCodimAffineSubspace_map_iff e).mpr hL
    obtain ⟨y, ⟨x, hxB, rfl⟩, hyL⟩ := h (L.map e.toAffineMap) hmap
    rw [← SetLike.mem_coe, AffineSubspace.coe_map] at hyL
    obtain ⟨x', hx'L, hx'eq⟩ := hyL
    have hxx' : x' = x := e.injective hx'eq
    exact ⟨x, hxB, hxx' ▸ hx'L⟩
  · intro h L' hL'
    have hpre : IsCodimAffineSubspace K d (L'.map e.symm.toAffineMap) :=
      (AffineEquiv.isCodimAffineSubspace_map_iff e.symm).mpr hL'
    obtain ⟨x, hxB, hxL⟩ := h (L'.map e.symm.toAffineMap) hpre
    refine ⟨e x, ⟨x, hxB, rfl⟩, ?_⟩
    rw [← SetLike.mem_coe, AffineSubspace.coe_map] at hxL
    obtain ⟨y, hyL', hyeq⟩ := hxL
    have hy : e x = y := by
      have := congrArg e hyeq
      simpa using this.symm
    exact hy ▸ hyL'

/-- Translation by a vector `v : V` preserves `IsBlockingSet`. -/
theorem isBlockingSet_image_add_right_iff (v : V) {d : ℕ} {B : Set V} :
    IsBlockingSet K d ((· + v) '' B) ↔ IsBlockingSet K d B := by
  have heq : ((· + v) : V → V) = ⇑(AffineEquiv.constVAdd K V v) := by
    ext x
    simp [add_comm]
  rw [heq]
  exact AffineEquiv.isBlockingSet_image_iff (AffineEquiv.constVAdd K V v)

end BlockingSets

section BlockingNumbers

/-- Minimum cardinality `a_d(n, F)` of a `d`-blocking set in `Fin n → F` over a finite field `F`. -/
@[expose]
noncomputable def affineBlockingNumber (d n : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := ‹Fintype F›
  sInf {k : ℕ | ∃ B : Finset (Fin n → F), IsBlockingSet F d (B : Set (Fin n → F)) ∧ B.card = k}

/-- Definitional unfolding of `PaperLib.AffineBlocking.affineBlockingNumber`. -/
theorem affineBlockingNumber_def (d n : ℕ) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber d n F =
      sInf {k : ℕ | ∃ B : Finset (Fin n → F),
        IsBlockingSet F d (B : Set (Fin n → F)) ∧ B.card = k} :=
  rfl

/-- Existence of an extremal `d`-blocking `Finset` achieving `affineBlockingNumber d n F`. -/
theorem affineBlockingNumber_spec (d n : ℕ) (F : Type*) [Field F] [Fintype F] :
    ∃ B : Finset (Fin n → F),
      IsBlockingSet F d (B : Set (Fin n → F)) ∧ B.card = affineBlockingNumber d n F :=
  have hmem :
      affineBlockingNumber d n F ∈
        {k : ℕ | ∃ B : Finset (Fin n → F),
          IsBlockingSet F d (B : Set (Fin n → F)) ∧ B.card = k} :=
    Nat.sInf_mem ⟨(Finset.univ : Finset (Fin n → F)).card, Finset.univ,
      by rw [Finset.coe_univ]; exact isBlockingSet_univ F d, rfl⟩
  hmem

/-- Every finite `d`-blocking set in `Fin n → F` has size at least `affineBlockingNumber d n F`. -/
theorem IsBlockingSet.affineBlockingNumber_le {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    {B : Finset (Fin n → F)} (hB : IsBlockingSet F d (B : Set (Fin n → F))) :
    affineBlockingNumber d n F ≤ B.card :=
  Nat.sInf_le ⟨B, hB, rfl⟩

/-- `m ≤ affineBlockingNumber d n F` iff every finite `d`-blocking set has size at least `m`. -/
theorem le_affineBlockingNumber_iff {d n m : ℕ} {F : Type*} [Field F] [Fintype F] :
    m ≤ affineBlockingNumber d n F ↔
      ∀ B : Finset (Fin n → F), IsBlockingSet F d (B : Set (Fin n → F)) → m ≤ B.card := by
  refine ⟨fun hm B hB ↦ hm.trans hB.affineBlockingNumber_le, fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := affineBlockingNumber_spec d n F
  rw [← hcard]
  exact h B hB

/-- `affineBlockingNumber d n F ≤ m` iff there exists a finite `d`-blocking set of size `≤ m`. -/
theorem affineBlockingNumber_le_iff {d n m : ℕ} {F : Type*} [Field F] [Fintype F] :
    affineBlockingNumber d n F ≤ m ↔
      ∃ B : Finset (Fin n → F), IsBlockingSet F d (B : Set (Fin n → F)) ∧ B.card ≤ m := by
  refine ⟨fun hm ↦ ?_, fun ⟨B, hB, hm⟩ ↦ hB.affineBlockingNumber_le.trans hm⟩
  obtain ⟨B, hB, hcard⟩ := affineBlockingNumber_spec d n F
  exact ⟨B, hB, hcard ▸ hm⟩

/-- The `d`-blocking number of `Fin n → F` is at most `(#F)^n`. -/
theorem affineBlockingNumber_le_pow (d n : ℕ) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber d n F ≤ Fintype.card F ^ n := by
  have h := (isBlockingSet_univ F (V := Fin n → F) d)
  rw [← Finset.coe_univ] at h
  simpa using h.affineBlockingNumber_le

/-- When `d ≤ n`, `affineBlockingNumber d n F` is strictly positive. -/
theorem affineBlockingNumber_pos {d n : ℕ} (hd : d ≤ n) (F : Type*) [Field F] [Fintype F] :
    0 < affineBlockingNumber d n F := by
  obtain ⟨B, hB, hcard⟩ := affineBlockingNumber_spec d n F
  rw [← hcard, Finset.card_pos, ← Finset.coe_nonempty]
  have hd' : d ≤ Module.finrank F (Fin n → F) := by simpa using hd
  exact hB.nonempty hd'

/-- Blocking the whole space (codimension `0`) requires a single point. -/
@[simp]
theorem affineBlockingNumber_zero (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber 0 n F = 1 := by
  apply le_antisymm
  · classical
    have h0 : IsBlockingSet F 0 (({0} : Finset (Fin n → F)) : Set (Fin n → F)) := by
      rw [isBlockingSet_iff]
      intro L hL
      rw [isCodimAffineSubspace_zero_iff] at hL
      subst hL
      exact ⟨0, by simp, trivial⟩
    simpa using h0.affineBlockingNumber_le
  · exact affineBlockingNumber_pos (Nat.zero_le n) F

/-- Blocking all points (codimension `n`) in `Fin n → F` requires all `(#F)^n` points. -/
@[simp]
theorem affineBlockingNumber_self (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    affineBlockingNumber n n F = Fintype.card F ^ n := by
  apply le_antisymm (affineBlockingNumber_le_pow n n F)
  rw [le_affineBlockingNumber_iff]
  intro B hB
  suffices hEq : B = Finset.univ by simp [hEq]
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hsing :
      IsCodimAffineSubspace F n (AffineSubspace.mk' x (⊥ : Submodule F (Fin n → F))) := by
    rw [isCodimAffineSubspace_fin_iff, AffineSubspace.direction_mk', finrank_bot, zero_add]
    exact ⟨AffineSubspace.mk'_nonempty x ⊥, rfl⟩
  obtain ⟨y, hyB, hyx⟩ := hB _ hsing
  simp only [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, sub_eq_zero] at hyx
  exact hyx ▸ hyB

private def ringEquivPi {F₁ F₂ : Type*} [Semiring F₁] [Semiring F₂] (e : F₁ ≃+* F₂) (n : ℕ) :
    (Fin n → F₁) ≃+ (Fin n → F₂) where
  toFun x i := e (x i)
  invFun y i := e.symm (y i)
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp

@[simp]
private theorem ringEquivPi_apply {F₁ F₂ : Type*} [Semiring F₁] [Semiring F₂] (e : F₁ ≃+* F₂)
    (n : ℕ) (x : Fin n → F₁) (i : Fin n) :
    ringEquivPi e n x i = e (x i) :=
  rfl

private def mapSubmoduleRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    {n : ℕ} (U : Submodule F₁ (Fin n → F₁)) : Submodule F₂ (Fin n → F₂) where
  carrier := ringEquivPi e n '' (U : Set (Fin n → F₁))
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, U.add_mem hx hy, map_add _ x y⟩
  zero_mem' := ⟨0, U.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨e.symm c • x, U.smul_mem (e.symm c) hx, ?_⟩
    ext i
    simp

private theorem finrank_mapSubmoduleRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {n : ℕ} (U : Submodule F₁ (Fin n → F₁)) :
    Module.finrank F₂ (mapSubmoduleRingEquiv e U) = Module.finrank F₁ U := by
  let b := Module.finBasis F₁ U
  let g : Fin (Module.finrank F₁ U) → mapSubmoduleRingEquiv e U := fun j ↦
    ⟨ringEquivPi e n (b j : Fin n → F₁), ⟨(b j : Fin n → F₁), (b j).property, rfl⟩⟩
  have hli : LinearIndependent F₂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : (∑ i, c i • ringEquivPi e n (b i : Fin n → F₁) : Fin n → F₂) = 0 := by
      simpa [g] using congrArg Subtype.val hc
    have hpre : (∑ i, e.symm (c i) • (b i : Fin n → F₁) : Fin n → F₁) = 0 := by
      apply (ringEquivPi e n).injective
      rw [map_zero, map_sum, ← hval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext k
      simp
    have hsub : ∑ i, e.symm (c i) • b i = 0 := Subtype.ext (by simpa using hpre)
    have hcj : e.symm (c j) = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub j
    exact (map_eq_zero_iff e.symm e.symm.injective).mp hcj
  have hspan : Submodule.span F₂ (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    have ⟨x, hx, hxv⟩ : ∃ x ∈ U, ringEquivPi e n x = v := hv
    have hxval : (∑ i, b.repr ⟨x, hx⟩ i • (b i : Fin n → F₁) : Fin n → F₁) = x := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    have hsum : ∑ i, e (b.repr ⟨x, hx⟩ i) • g i = ⟨v, hv⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change _ = v
      conv_rhs => rw [← hxv, ← hxval, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext k
      simp [g]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ : Module.Basis (Fin (Module.finrank F₁ U)) F₂ (mapSubmoduleRingEquiv e U) :=
    Module.Basis.mk hli hspan.ge
  rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]

private theorem isBlockingSet_image_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {d n : ℕ} {B : Set (Fin n → F₁)} (hB : IsBlockingSet F₁ d B) :
    IsBlockingSet F₂ d (ringEquivPi e n '' B) := by
  rw [isBlockingSet_iff]
  intro L₂ hL₂
  rw [isCodimAffineSubspace_fin_iff] at hL₂
  obtain ⟨⟨p₂, hp₂⟩, hdim₂⟩ := hL₂
  let U₁ := mapSubmoduleRingEquiv e.symm L₂.direction
  let p₁ := ringEquivPi e.symm n p₂
  let L₁ := AffineSubspace.mk' p₁ U₁
  have hL₁ : IsCodimAffineSubspace F₁ d L₁ := by
    rw [isCodimAffineSubspace_fin_iff]
    refine ⟨AffineSubspace.mk'_nonempty p₁ U₁, ?_⟩
    rw [AffineSubspace.direction_mk', finrank_mapSubmoduleRingEquiv, hdim₂]
  obtain ⟨x₁, hx₁B, hx₁L⟩ := hB L₁ hL₁
  refine ⟨ringEquivPi e n x₁, ⟨x₁, hx₁B, rfl⟩, ?_⟩
  rw [← AffineSubspace.mk'_eq hp₂, AffineSubspace.mem_mk', vsub_eq_sub]
  rw [AffineSubspace.mem_mk', vsub_eq_sub] at hx₁L
  obtain ⟨v₂, hv₂, hvEq⟩ := hx₁L
  have hdiff : ringEquivPi e n x₁ - p₂ = v₂ := by
    have h1 := congrArg (ringEquivPi e n) hvEq
    have h2 : ringEquivPi e n (ringEquivPi e.symm n v₂) = v₂ := by
      ext i
      simp
    have h3 : ringEquivPi e n (x₁ - p₁) = ringEquivPi e n x₁ - p₂ := by
      ext i
      simp [p₁]
    rw [h2, h3] at h1
    exact h1.symm
  exact hdiff ▸ hv₂

private theorem affineBlockingNumber_le_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (d n : ℕ) :
    affineBlockingNumber d n F₂ ≤ affineBlockingNumber d n F₁ := by
  classical
  obtain ⟨B, hB, hcard⟩ := affineBlockingNumber_spec d n F₁
  let B₂ : Finset (Fin n → F₂) := B.image (ringEquivPi e n)
  have hcoe : (B₂ : Set (Fin n → F₂)) = ringEquivPi e n '' (B : Set (Fin n → F₁)) := by
    simp [B₂]
  have hB₂ : IsBlockingSet F₂ d (B₂ : Set (Fin n → F₂)) := by
    rw [hcoe]
    exact isBlockingSet_image_ringEquiv e hB
  have hcard₂ : B₂.card = B.card := Finset.card_image_of_injective B (ringEquivPi e n).injective
  calc
    affineBlockingNumber d n F₂ ≤ B₂.card := hB₂.affineBlockingNumber_le
    _ = affineBlockingNumber d n F₁ := by rw [hcard₂, hcard]

/-- Field isomorphism invariance of `PaperLib.AffineBlocking.affineBlockingNumber`: isomorphic
finite fields have equal `d`-blocking numbers in every dimension `n`. -/
theorem RingEquiv.affineBlockingNumber_eq {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (d n : ℕ) :
    affineBlockingNumber d n F₁ = affineBlockingNumber d n F₂ :=
  le_antisymm (affineBlockingNumber_le_of_ringEquiv e.symm d n)
    (affineBlockingNumber_le_of_ringEquiv e d n)

/-- Minimum cardinality `a_d(n, q)` of a `d`-blocking set in `AG(n, q)` for a prime power `q`,
defined via `GaloisField` when `IsPrimePow q` and `0` otherwise. -/
@[expose]
noncomputable def affineBlockingNumberPrimePow (d n q : ℕ) : ℕ :=
  if hq : IsPrimePow q then
    let _ : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
    let _ : Fintype (GaloisField q.minFac (Nat.log q.minFac q)) :=
      Fintype.ofFinite (GaloisField q.minFac (Nat.log q.minFac q))
    affineBlockingNumber d n (GaloisField q.minFac (Nat.log q.minFac q))
  else
    0

/-- Definitional unfolding of `PaperLib.AffineBlocking.affineBlockingNumberPrimePow`. -/
theorem affineBlockingNumberPrimePow_def (d n q : ℕ) :
    affineBlockingNumberPrimePow d n q =
      if hq : IsPrimePow q then
        let _ : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
        let _ : Fintype (GaloisField q.minFac (Nat.log q.minFac q)) :=
          Fintype.ofFinite (GaloisField q.minFac (Nat.log q.minFac q))
        affineBlockingNumber d n (GaloisField q.minFac (Nat.log q.minFac q))
      else
        0 :=
  rfl

/-- When `q` is not a prime power, `affineBlockingNumberPrimePow d n q = 0`. -/
@[simp]
theorem affineBlockingNumberPrimePow_of_not_isPrimePow (d n : ℕ) {q : ℕ} (hq : ¬ IsPrimePow q) :
    affineBlockingNumberPrimePow d n q = 0 := by
  simp [affineBlockingNumberPrimePow_def, hq]

/-- For every finite field `F` of cardinality `q`, `affineBlockingNumberPrimePow d n q` equals
`affineBlockingNumber d n F`. -/
theorem affineBlockingNumberPrimePow_eq_of_card_eq (d n : ℕ) (F : Type*) [Field F] [Fintype F]
    {q : ℕ} (hqF : Fintype.card F = q) :
    affineBlockingNumberPrimePow d n q = affineBlockingNumber d n F := by
  subst hqF
  obtain ⟨p, hp_char⟩ := CharP.exists F
  obtain ⟨k, hp_prime, hcard⟩ := FiniteField.card F p
  set q₀ := Fintype.card F
  have hq : IsPrimePow q₀ := by
    rw [isPrimePow_nat_iff]
    exact ⟨p, (k : ℕ), hp_prime, k.pos, hcard.symm⟩
  rw [affineBlockingNumberPrimePow_def, dite_eq_left_of_eq_true (eq_true hq)]
  let _ : Fact q₀.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  let _ : Fintype (GaloisField q₀.minFac (Nat.log q₀.minFac q₀)) :=
    Fintype.ofFinite (GaloisField q₀.minFac (Nat.log q₀.minFac q₀))
  have hmin : q₀.minFac = p := by
    rw [hcard]
    exact hp_prime.pow_minFac k.ne_zero
  have hlog : Nat.log q₀.minFac q₀ = (k : ℕ) := by
    rw [hmin, hcard, Nat.log_pow hp_prime.one_lt]
  have hk_ne : Nat.log q₀.minFac q₀ ≠ 0 := by
    rw [hlog]
    exact k.ne_zero
  have hGF_card : Fintype.card (GaloisField q₀.minFac (Nat.log q₀.minFac q₀)) = q₀ := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q₀.minFac (Nat.log q₀.minFac q₀) hk_ne,
      hlog, hmin, ← hcard]
  exact RingEquiv.affineBlockingNumber_eq (FiniteField.ringEquivOfCardEq hGF_card) d n

/-- Over a prime `p`, `affineBlockingNumberPrimePow d n p` coincides with
`affineBlockingNumber d n (ZMod p)`. -/
@[simp]
theorem affineBlockingNumberPrimePow_prime (d n p : ℕ) [Fact p.Prime] :
    affineBlockingNumberPrimePow d n p = affineBlockingNumber d n (ZMod p) :=
  affineBlockingNumberPrimePow_eq_of_card_eq d n (ZMod p) (ZMod.card p)

end BlockingNumbers

end PaperLib.AffineBlocking
