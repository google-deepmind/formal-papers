module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.Algebra.LeavittPathAlgebra.Examples
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
import PaperLib.Algebra.KTheory.LeavittPathAlgebra.ExactSequence
import PaperLib.Meta.Megatheorem

/-!
# Algebraic `K₁` and `K₂` of the Rose Leavitt Algebra `L_K(1, d)` (Ara–Brustenga–Cortiñas)

Specializing the general finite-quiver Ara–Brustenga–Cortiñas exact sequence
(`PaperLib.Algebra.KTheory.ara_brustenga_cortinas_exact_seq_k1_k2`, from Theorem 7.6 of Ara,
Brustenga, and Cortiñas (2009)) to the `d`-petal rose quiver `TauCeti.RoseQuiver d` (`d ≥ 2`) over
a field `K` (`TauCeti.leavittAlgebra K d = L_K(1, d)`), where the transpose incidence operator
`1 - A^t` acts by `1 - d`, yields:

1. **`K₁(L_K(1, d)) ≅ Kˣ / (Kˣ)^{d - 1}`**: the scalar unit stabilization
   `roseScalarK1Hom K d : Kˣ →* TauCeti.AlgebraicK1 (TauCeti.leavittAlgebra K d)` is surjective
   with kernel `(powMonoidHom (d - 1)).range` (in particular `K₁(L_K(1, 2)) = 1` for every field
   `K`).
2. **Exactness at `K₂(L_K(1, d))`**: the quotient of
   `PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d)` by the image
   `roseScalarK2Range K d` of
   `K₂(K) →* K₂(L_K(1, d))` is isomorphic to the `(d - 1)`-th
   roots-of-unity subgroup `(powMonoidHom (α := Kˣ) (d - 1)).ker = μ_{d - 1}(K)`.

## Main definitions

* `PaperLib.Algebra.KTheory.roseScalarK1Hom`: scalar unit homomorphism
  `Kˣ →* K₁(L_K(1, d))` induced by `algebraMap K (TauCeti.leavittAlgebra K d)`.
* `PaperLib.Algebra.KTheory.roseScalarK2Hom`,
  `PaperLib.Algebra.KTheory.roseScalarK2Range`: scalar `K₂` homomorphism
  `K₂(K) →* K₂(L_K(1, d))` and its image subgroup.
* `PaperLib.Algebra.KTheory.roseAlgebraicK1EquivQuotientPow`: group isomorphism
  `Kˣ ⧸ (Kˣ)^{d - 1} ≃* K₁(L_K(1, d))` for a field `K` and `2 ≤ d`.
* `PaperLib.Algebra.KTheory.roseAlgebraicK2QuotientEquiv`,
  `PaperLib.Algebra.KTheory.roseAlgebraicK2EquivRootsOfUnityOfSubsingleton`:
  group isomorphisms identifying `K₂(L_K(1, d)) ⧸ im(K₂(K))` (and `K₂(L_K(1, d))` when `K₂(K)` is
  trivial) with `μ_{d - 1}(K)`.

## Main results

* `PaperLib.Algebra.KTheory.roseScalarK1Hom_apply`,
  `PaperLib.Algebra.KTheory.roseScalarK1Hom_eq_map_comp_ofUnits`,
  `PaperLib.Algebra.KTheory.roseScalarK2Hom_apply`,
  `PaperLib.Algebra.KTheory.roseScalarK2Hom_mem_roseScalarK2Range`,
  `PaperLib.Algebra.KTheory.mem_roseScalarK2Range_iff`: evaluation, functoriality, and range
  membership lemmas for the scalar `K₁` and `K₂` homomorphisms.
* `PaperLib.Algebra.KTheory.surjective_roseScalarK1Hom`,
  `PaperLib.Algebra.KTheory.ker_roseScalarK1Hom`,
  `PaperLib.Algebra.KTheory.nonempty_roseAlgebraicK2QuotientEquiv`: `@[megatheorem_corollary]`
  theorems specializing `ara_brustenga_cortinas_exact_seq_k1_k2` to `RoseQuiver d` (`2 ≤ d`).
* `PaperLib.Algebra.KTheory.roseAlgebraicK1EquivQuotientPow_apply`,
  `PaperLib.Algebra.KTheory.roseAlgebraicK1EquivQuotientPow_symm_roseScalarK1Hom`,
  `PaperLib.Algebra.KTheory.mem_ker_roseScalarK1Hom_iff`,
  `PaperLib.Algebra.KTheory.subsingleton_roseAlgebraicK1_two`,
  `PaperLib.Algebra.KTheory.roseAlgebraicK2QuotientEquiv_mk_roseScalarK2Hom`,
  `PaperLib.Algebra.KTheory.pow_sub_one_val_roseAlgebraicK2QuotientEquiv`,
  `PaperLib.Algebra.KTheory.roseAlgebraicK2EquivRootsOfUnityOfSubsingleton_apply`,
  `PaperLib.Algebra.KTheory.pow_sub_one_val_roseAlgebraicK2EquivRootsOfUnityOfSubsingleton`:
  `@[megatheorem_corollary]` evaluation, annihilation, and vanishing results.
* `PaperLib.Algebra.KTheory.bijective_roseScalarK1Hom_zero`,
  `PaperLib.Algebra.KTheory.nontrivial_roseAlgebraicK1_rat_zero`,
  `PaperLib.Algebra.KTheory.not_surjective_roseScalarK1Hom_rat_one`: `d = 0` base case,
  non-degeneracy witness, and `d = 1` hypothesis-sharpness result proved under standard Lean
  axioms.

## References

* P. Ara, M. Brustenga, and G. Cortiñas, *`K`-theory of Leavitt path algebras*,
  Münster J. Math. **2** (2009), 5–34, arXiv:0903.0056.
* P. Ara and M. Brustenga, *Module theory over Leavitt path algebras and `K`-theory*,
  J. Pure Appl. Algebra **214** (2010), 1131–1151, doi:10.1016/j.jpaa.2009.10.001.
* G. Abrams, P. Ara, and M. Siles Molina, *Leavitt Path Algebras*,
  Lecture Notes in Mathematics **2191**, Springer, 2017, doi:10.1007/978-1-4471-7344-1.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).

## Tags

Leavitt path algebra, rose quiver, algebraic K-theory, K1, K2, roots of unity
-/

public section

universe u

namespace PaperLib.Algebra.KTheory

/-- Scalar unit homomorphism `Kˣ →* K₁(L_K(1, d))` induced by `algebraMap K (leavittAlgebra K d)`
and `TauCeti.AlgebraicK1.ofUnits`. -/
noncomputable def roseScalarK1Hom (K : Type u) [CommRing K] (d : ℕ) :
    Kˣ →* TauCeti.AlgebraicK1 (TauCeti.leavittAlgebra K d) :=
  (TauCeti.AlgebraicK1.ofUnits (TauCeti.leavittAlgebra K d)).comp
    (Units.map (algebraMap K (TauCeti.leavittAlgebra K d)).toMonoidHom)

/-- Pointwise evaluation of `PaperLib.Algebra.KTheory.roseScalarK1Hom`. -/
theorem roseScalarK1Hom_apply (K : Type u) [CommRing K] (d : ℕ) (u : Kˣ) :
    roseScalarK1Hom K d u =
      TauCeti.AlgebraicK1.ofUnits (TauCeti.leavittAlgebra K d)
        (Units.map (algebraMap K (TauCeti.leavittAlgebra K d)).toMonoidHom u) := by
  rw [roseScalarK1Hom, MonoidHom.comp_apply]

/-- Compatibility of `roseScalarK1Hom` with covariant functoriality `TauCeti.AlgebraicK1.map`. -/
theorem roseScalarK1Hom_eq_map_comp_ofUnits (K : Type u) [CommRing K] (d : ℕ) :
    roseScalarK1Hom K d =
      (TauCeti.AlgebraicK1.map (algebraMap K (TauCeti.leavittAlgebra K d))).comp
        (TauCeti.AlgebraicK1.ofUnits K) := by
  ext u
  rw [roseScalarK1Hom_apply, MonoidHom.comp_apply, TauCeti.AlgebraicK1.map_ofUnits,
    ← RingHom.toMonoidHom_eq_coe]

/-- Scalar inclusion homomorphism `K₂(K) →* K₂(L_K(1, d))` induced by
`algebraMap K (leavittAlgebra K d)`. -/
noncomputable def roseScalarK2Hom (K : Type u) [CommRing K] (d : ℕ) :
    AlgebraicK2 K →* AlgebraicK2 (TauCeti.leavittAlgebra K d) :=
  PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap K (TauCeti.leavittAlgebra K d))

/-- Pointwise evaluation of `PaperLib.Algebra.KTheory.roseScalarK2Hom`. -/
theorem roseScalarK2Hom_apply (K : Type u) [CommRing K] (d : ℕ) (x : AlgebraicK2 K) :
    roseScalarK2Hom K d x =
      PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap K (TauCeti.leavittAlgebra K d)) x := by
  rw [roseScalarK2Hom]

/-- Image subgroup of `K₂(K) →* K₂(L_K(1, d))` inside `AlgebraicK2 (leavittAlgebra K d)`. -/
noncomputable def roseScalarK2Range (K : Type u) [CommRing K] (d : ℕ) :
    Subgroup (PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d)) :=
  (roseScalarK2Hom K d).range

/-- Every element in the image of `roseScalarK2Hom` lies in `roseScalarK2Range`. -/
@[simp]
theorem roseScalarK2Hom_mem_roseScalarK2Range (K : Type u) [CommRing K] (d : ℕ)
    (x : PaperLib.Algebra.KTheory.AlgebraicK2 K) :
    roseScalarK2Hom K d x ∈ roseScalarK2Range K d :=
  ⟨x, rfl⟩

/-- Membership characterization for `roseScalarK2Range`. -/
theorem mem_roseScalarK2Range_iff (K : Type u) [CommRing K] (d : ℕ)
    (y : PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d)) :
    y ∈ roseScalarK2Range K d ↔ ∃ x : AlgebraicK2 K, roseScalarK2Hom K d x = y :=
  Iff.rfl

private lemma roseQuiver_vertex_isRegular {d : ℕ} (hd : 2 ≤ d) :
    _root_.Quiver.IsRegularVertex (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver d) := by
  have _ : NeZero d := ⟨by omega⟩
  exact TauCeti.RoseQuiver.isRegularVertex_roseQuiver

private lemma roseQuiver_finite_hom (d : ℕ) (a b : TauCeti.RoseQuiver d) :
    Finite (a ⟶ b) := by
  cases a
  cases b
  exact Finite.of_fintype (Fin d)

private lemma mul_inv_pow_eq_inv_pow_sub_one {M : Type*} [CommGroup M] {d : ℕ} (hd : 1 ≤ d)
    (x : M) : x * (x ^ d)⁻¹ = x⁻¹ ^ (d - 1) := by
  rw [inv_pow]
  refine eq_inv_of_mul_eq_one_right ?_
  calc x ^ (d - 1) * (x * (x ^ d)⁻¹)
      = (x ^ (d - 1) * x) * (x ^ d)⁻¹ := by rw [mul_assoc]
    _ = x ^ (d - 1 + 1) * (x ^ d)⁻¹ := by rw [pow_succ]
    _ = x ^ d * (x ^ d)⁻¹ := by rw [Nat.sub_add_cancel hd]
    _ = 1 := mul_inv_cancel (x ^ d)

private lemma leavittIncidenceHom_roseQuiver_apply {d : ℕ} (hd : 2 ≤ d) (M : Type*) [CommGroup M]
    (f : {a : TauCeti.RoseQuiver d // _root_.Quiver.IsRegularVertex a} → M) :
    leavittIncidenceHom (TauCeti.RoseQuiver d) M f TauCeti.RoseQuiver.vertex =
      (f ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩)⁻¹ ^ (d - 1) := by
  let _ : Unique {a : TauCeti.RoseQuiver d // _root_.Quiver.IsRegularVertex a} :=
    { default := ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩
      uniq := fun ⟨a, _⟩ ↦ by cases a; rfl }
  let _ : Fintype {a : TauCeti.RoseQuiver d // _root_.Quiver.IsRegularVertex a} :=
    Fintype.ofSubsingleton ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩
  rw [leavittIncidenceHom_apply, dite_eq_left (roseQuiver_vertex_isRegular hd), Fintype.prod_unique]
  change f ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩ *
      (f ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩ ^ Nat.card (Fin d))⁻¹ = _
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact mul_inv_pow_eq_inv_pow_sub_one (by omega) _

private lemma roseScalarK1Hom_eq_leavittVertexK1Hom_const (K : Type u) [CommRing K] (d : ℕ)
    (u : Kˣ) :
    roseScalarK1Hom K d u = leavittVertexK1Hom K (TauCeti.RoseQuiver d) (fun _ ↦ u) := by
  rw [roseScalarK1Hom_apply, leavittVertexK1Hom_const]

private lemma roseScalarK2Range_eq_leavittVertexK2Hom_range (K : Type u) [CommRing K] (d : ℕ) :
    roseScalarK2Range K d = (leavittVertexK2Hom K (TauCeti.RoseQuiver d)).range := by
  let eK : K ≃+* (TauCeti.RoseQuiver d → K) :=
    { toFun c _ := c
      invFun f := f TauCeti.RoseQuiver.vertex
      left_inv _ := rfl
      right_inv f := by ext a; cases a; rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  have hcomp : (leavittVertexDiagAlgHom K (TauCeti.RoseQuiver d)).toRingHom.comp eK.toRingHom =
      algebraMap K (TauCeti.leavittAlgebra K d) := by
    refine RingHom.ext fun c ↦ ?_
    exact leavittVertexDiagAlgHom_const K (TauCeti.RoseQuiver d) c
  have hhom :
      roseScalarK2Hom K d =
        (leavittVertexK2Hom K (TauCeti.RoseQuiver d)).comp
          (PaperLib.Algebra.KTheory.AlgebraicK2.map eK.toRingHom) := by
    ext x
    rw [roseScalarK2Hom_apply, MonoidHom.comp_apply, leavittVertexK2Hom_apply,
      ← MonoidHom.comp_apply, ← PaperLib.Algebra.KTheory.AlgebraicK2.map_comp, hcomp]
  have hsurj : Function.Surjective (AlgebraicK2.map eK.toRingHom) := fun y ↦ by
    refine ⟨PaperLib.Algebra.KTheory.AlgebraicK2.map eK.symm.toRingHom y, ?_⟩
    have hid : eK.toRingHom.comp eK.symm.toRingHom = RingHom.id (TauCeti.RoseQuiver d → K) :=
      RingHom.ext fun f ↦ eK.apply_symm_apply f
    rw [← MonoidHom.comp_apply, ← AlgebraicK2.map_comp, hid, AlgebraicK2.map_id,
      MonoidHom.id_apply]
  rw [roseScalarK2Range, hhom, MonoidHom.range_comp]
  have htop : (PaperLib.Algebra.KTheory.AlgebraicK2.map eK.toRingHom).range = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ hsurj y
  rw [htop, Subgroup.map_top]

/-- **Ara–Brustenga–Cortiñas Theorem for `L_K(1, d)` (`K₁` surjectivity).** Over any field `K` and
for every integer `d ≥ 2`, the scalar homomorphism `roseScalarK1Hom K d : Kˣ →* K₁(L_K(1, d))` is
surjective (since `1 - d : ℤ → ℤ` on `K₀(K)` is injective).

Literature citation:
* P. Ara, M. Brustenga, and G. Cortiñas, *`K`-theory of Leavitt path algebras*, Münster Journal of
  Mathematics 2 (2009), 5–34, Theorem 7.6. -/
@[megatheorem_corollary]
theorem surjective_roseScalarK1Hom (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (roseScalarK1Hom K d) := by
  have _ := roseQuiver_finite_hom d
  obtain ⟨_, d₁, _, _, _, hkerd1, hrngd1⟩ :=
    ara_brustenga_cortinas_exact_seq_k1_k2 K (TauCeti.RoseQuiver d)
  have hker_bot : (leavittIncidenceHom (TauCeti.RoseQuiver d) (Multiplicative ℤ)).ker = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Subgroup.mem_bot]
    funext ⟨a, ha⟩
    cases a
    have hval := congrFun (MonoidHom.mem_ker.mp hf) TauCeti.RoseQuiver.vertex
    rw [leavittIncidenceHom_roseQuiver_apply hd] at hval
    have hadd := congrArg Multiplicative.toAdd hval
    simp only [Pi.one_apply, toAdd_pow, toAdd_inv, toAdd_one, nsmul_eq_mul, mul_neg, neg_eq_zero,
      mul_eq_zero] at hadd
    have hd_ne : ((d - 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hz : Multiplicative.toAdd (f ⟨TauCeti.RoseQuiver.vertex, ha⟩) = 0 :=
      hadd.resolve_left hd_ne
    exact Multiplicative.toAdd.injective (by rw [hz, Pi.one_apply, toAdd_one])
  have hrng_top : (leavittVertexK1Hom K (TauCeti.RoseQuiver d)).range = ⊤ := by
    rw [← hkerd1, eq_top_iff]
    intro x _
    have hx : d₁ x ∈ d₁.range := ⟨x, rfl⟩
    rw [hrngd1, hker_bot, Subgroup.mem_bot] at hx
    exact MonoidHom.mem_ker.mpr hx
  intro y
  have hy : y ∈ (leavittVertexK1Hom K (TauCeti.RoseQuiver d)).range := by
    rw [hrng_top]; trivial
  obtain ⟨u, rfl⟩ := hy
  refine ⟨u TauCeti.RoseQuiver.vertex, ?_⟩
  rw [roseScalarK1Hom_eq_leavittVertexK1Hom_const]

/-- **Ara–Brustenga–Cortiñas Theorem for `L_K(1, d)` (`K₁` kernel).** Over any field `K` and for
every integer `d ≥ 2`, the kernel of `roseScalarK1Hom K d : Kˣ →* K₁(L_K(1, d))` equals the
subgroup `(Kˣ)^{d - 1}` (`(powMonoidHom (d - 1)).range`).

Literature citation:
* P. Ara, M. Brustenga, and G. Cortiñas, *`K`-theory of Leavitt path algebras*, Münster Journal of
  Mathematics 2 (2009), 5–34, Theorem 7.6. -/
@[megatheorem_corollary]
theorem ker_roseScalarK1Hom (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    (roseScalarK1Hom K d).ker = (powMonoidHom (α := Kˣ) (d - 1)).range := by
  have _ := roseQuiver_finite_hom d
  obtain ⟨_, _, _, _, hker1, _, _⟩ :=
    ara_brustenga_cortinas_exact_seq_k1_k2 K (TauCeti.RoseQuiver d)
  ext u
  rw [MonoidHom.mem_ker, roseScalarK1Hom_eq_leavittVertexK1Hom_const, ← MonoidHom.mem_ker, hker1,
    MonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    have hval := congrFun hf TauCeti.RoseQuiver.vertex
    rw [leavittIncidenceHom_roseQuiver_apply hd] at hval
    exact ⟨(f ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩)⁻¹, hval⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun _ ↦ v⁻¹, ?_⟩
    funext a
    cases a
    rw [leavittIncidenceHom_roseQuiver_apply hd, inv_inv]
    exact hv

/-- **Ara–Brustenga–Cortiñas Theorem for `L_K(1, d)` (`K₂` exact sequence).** Over any field `K`
and for every integer `d ≥ 2`, the exact sequence
`K₂(K) → K₂(L_K(1, d)) → K₁(K) xrightarrow{1 - d} K₁(K)` identifies the quotient
`K₂(L_K(1, d)) ⧸ im(K₂(K) → K₂(L_K(1, d)))` with the `(d - 1)`-th roots-of-unity subgroup
`ker(u ↦ u^{d - 1} : Kˣ →* Kˣ)`.

Literature citation:
* P. Ara, M. Brustenga, and G. Cortiñas, *`K`-theory of Leavitt path algebras*, Münster Journal of
  Mathematics 2 (2009), 5–34, Theorem 7.6. -/
@[megatheorem_corollary]
theorem nonempty_roseAlgebraicK2QuotientEquiv (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Nonempty
      ((AlgebraicK2 (TauCeti.leavittAlgebra K d) ⧸ roseScalarK2Range K d) ≃*
        ↥(powMonoidHom (α := Kˣ) (d - 1)).ker) := by
  have _ := roseQuiver_finite_hom d
  obtain ⟨d₂, _, hker2, hrng2, _, _, _⟩ :=
    ara_brustenga_cortinas_exact_seq_k1_k2 K (TauCeti.RoseQuiver d)
  have hker_eq : roseScalarK2Range K d = d₂.ker := by
    rw [roseScalarK2Range_eq_leavittVertexK2Hom_range, hker2]
  let e1 : (AlgebraicK2 (TauCeti.leavittAlgebra K d) ⧸ roseScalarK2Range K d) ≃*
      d₂.range :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq).trans (QuotientGroup.quotientKerEquivRange d₂)
  let e2 : d₂.range ≃* (leavittIncidenceHom (TauCeti.RoseQuiver d) Kˣ).ker :=
    MulEquiv.subgroupCongr hrng2
  let e3 : (leavittIncidenceHom (TauCeti.RoseQuiver d) Kˣ).ker ≃*
      ↥(powMonoidHom (α := Kˣ) (d - 1)).ker :=
    { toFun := fun f ↦
        ⟨f.val ⟨TauCeti.RoseQuiver.vertex, roseQuiver_vertex_isRegular hd⟩, by
          have hval := congrFun (MonoidHom.mem_ker.mp f.property) TauCeti.RoseQuiver.vertex
          rw [leavittIncidenceHom_roseQuiver_apply hd, inv_pow, Pi.one_apply, inv_eq_one] at hval
          exact MonoidHom.mem_ker.mpr hval⟩
      invFun := fun u ↦
        ⟨fun _ ↦ u.val, by
          rw [MonoidHom.mem_ker]
          funext a
          cases a
          rw [leavittIncidenceHom_roseQuiver_apply hd, inv_pow, Pi.one_apply, inv_eq_one]
          exact MonoidHom.mem_ker.mp u.property⟩
      left_inv := fun f ↦ by
        ext ⟨a, ha⟩
        cases a
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨(e1.trans e2).trans e3⟩

/-- Canonical group isomorphism `Kˣ ⧸ (Kˣ)^{d - 1} ≃* K₁(L_K(1, d))` for a field `K` and `d ≥ 2`. -/
@[megatheorem_corollary]
noncomputable def roseAlgebraicK1EquivQuotientPow (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    (Kˣ ⧸ (powMonoidHom (α := Kˣ) (d - 1)).range) ≃*
      TauCeti.AlgebraicK1 (TauCeti.leavittAlgebra K d) :=
  (QuotientGroup.congr _ _ (MulEquiv.refl Kˣ) (by
    ext x
    simp [ker_roseScalarK1Hom K hd])).trans
    (QuotientGroup.quotientKerEquivOfSurjective (roseScalarK1Hom K d)
      (surjective_roseScalarK1Hom K hd))

/-- Evaluation of `roseAlgebraicK1EquivQuotientPow` on a coset `QuotientGroup.mk u`. -/
@[simp, megatheorem_corollary]
theorem roseAlgebraicK1EquivQuotientPow_apply (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d)
    (u : Kˣ) :
    roseAlgebraicK1EquivQuotientPow K hd (QuotientGroup.mk u) = roseScalarK1Hom K d u := by
  simp only [roseAlgebraicK1EquivQuotientPow, MulEquiv.trans_apply, QuotientGroup.congr_mk,
    MulEquiv.refl_apply]
  rfl

/-- Inverse evaluation of `roseAlgebraicK1EquivQuotientPow` on a scalar image
`roseScalarK1Hom K d u`. -/
@[simp, megatheorem_corollary]
theorem roseAlgebraicK1EquivQuotientPow_symm_roseScalarK1Hom (K : Type u) [Field K]
    {d : ℕ} (hd : 2 ≤ d) (u : Kˣ) :
    (roseAlgebraicK1EquivQuotientPow K hd).symm (roseScalarK1Hom K d u) =
      QuotientGroup.mk u := by
  rw [← roseAlgebraicK1EquivQuotientPow_apply K hd u, MulEquiv.symm_apply_apply]

/-- Triviality criterion in `K₁(L_K(1, d))`: a scalar unit `u : Kˣ` maps to `1` iff `u` is a
`(d - 1)`-th power in `Kˣ`. -/
@[megatheorem_corollary]
theorem mem_ker_roseScalarK1Hom_iff (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) (u : Kˣ) :
    roseScalarK1Hom K d u = 1 ↔ ∃ v : Kˣ, v ^ (d - 1) = u := by
  rw [← MonoidHom.mem_ker, ker_roseScalarK1Hom K hd, MonoidHom.mem_range]
  rfl

/-- Over every field `K`, the binary Leavitt algebra `L_K(1, 2)` has trivial `K₁`-group:
`K₁(L_K(1, 2)) = 1`. -/
@[megatheorem_corollary]
theorem subsingleton_roseAlgebraicK1_two (K : Type u) [Field K] :
    Subsingleton (TauCeti.AlgebraicK1 (TauCeti.leavittAlgebra K 2)) := by
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨u, rfl⟩ := surjective_roseScalarK1Hom K (le_refl 2) x
  have hu : u ∈ (roseScalarK1Hom K 2).ker := by
    rw [ker_roseScalarK1Hom K (le_refl 2)]
    exact ⟨u, pow_one u⟩
  exact MonoidHom.mem_ker.mp hu

/-- Group isomorphism `(K₂(L_K(1, d)) ⧸ roseScalarK2Range K d) ≃* μ_{d - 1}(K)` for `d ≥ 2`. -/
@[megatheorem_corollary]
noncomputable def roseAlgebraicK2QuotientEquiv (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    (PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d) ⧸ roseScalarK2Range K d) ≃*
      ↥(powMonoidHom (α := Kˣ) (d - 1)).ker :=
  Classical.choice (nonempty_roseAlgebraicK2QuotientEquiv K hd)

/-- Every scalar `K₂`-class vanishes under `roseAlgebraicK2QuotientEquiv`. -/
@[simp, megatheorem_corollary]
theorem roseAlgebraicK2QuotientEquiv_mk_roseScalarK2Hom (K : Type u) [Field K] {d : ℕ}
    (hd : 2 ≤ d) (x : PaperLib.Algebra.KTheory.AlgebraicK2 K) :
    roseAlgebraicK2QuotientEquiv K hd (QuotientGroup.mk (roseScalarK2Hom K d x)) = 1 := by
  have h1 : (QuotientGroup.mk (roseScalarK2Hom K d x) :
      AlgebraicK2 (TauCeti.leavittAlgebra K d) ⧸ roseScalarK2Range K d) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (roseScalarK2Hom_mem_roseScalarK2Range K d x)
  rw [h1, map_one]

/-- Every value of `roseAlgebraicK2QuotientEquiv` satisfies `u ^ (d - 1) = 1` in `Kˣ`. -/
@[simp, megatheorem_corollary]
theorem pow_sub_one_val_roseAlgebraicK2QuotientEquiv (K : Type u) [Field K] {d : ℕ}
    (hd : 2 ≤ d)
    (q : AlgebraicK2 (TauCeti.leavittAlgebra K d) ⧸ roseScalarK2Range K d) :
    ((roseAlgebraicK2QuotientEquiv K hd q : Kˣ) ^ (d - 1)) = 1 :=
  (roseAlgebraicK2QuotientEquiv K hd q).property

/-- Whenever `K₂(K)` is trivial (`[Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 K)]`),
`K₂(L_K(1, d))`
(`d ≥ 2`) is isomorphic to the subgroup `μ_{d - 1}(K) = ker(u ↦ u^{d - 1} : Kˣ →* Kˣ)` of
`(d - 1)`-th roots of unity in `Kˣ`. -/
@[megatheorem_corollary]
noncomputable def roseAlgebraicK2EquivRootsOfUnityOfSubsingleton (K : Type u) [Field K]
    [Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 K)] {d : ℕ} (hd : 2 ≤ d) :
    PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d) ≃*
      ↥(powMonoidHom (α := Kˣ) (d - 1)).ker := by
  have hbot : roseScalarK2Range K d = ⊥ := by
    rw [roseScalarK2Range, eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 1, map_one]
    exact Subgroup.one_mem ⊥
  exact (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.congr ⊥ (roseScalarK2Range K d) (MulEquiv.refl _)
      (by ext x; simp [hbot]))).trans
    (roseAlgebraicK2QuotientEquiv K hd)

/-- Unfolding `roseAlgebraicK2EquivRootsOfUnityOfSubsingleton` as `roseAlgebraicK2QuotientEquiv`
composed with the canonical quotient map. -/
@[simp, megatheorem_corollary]
theorem roseAlgebraicK2EquivRootsOfUnityOfSubsingleton_apply (K : Type u) [Field K]
    [Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 K)] {d : ℕ} (hd : 2 ≤ d)
    (x : PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d)) :
    roseAlgebraicK2EquivRootsOfUnityOfSubsingleton K hd x =
      roseAlgebraicK2QuotientEquiv K hd (QuotientGroup.mk x) := by
  rw [roseAlgebraicK2EquivRootsOfUnityOfSubsingleton]
  rfl

/-- Every value of `roseAlgebraicK2EquivRootsOfUnityOfSubsingleton` satisfies `u ^ (d - 1) = 1`
in `Kˣ`. -/
@[megatheorem_corollary]
theorem pow_sub_one_val_roseAlgebraicK2EquivRootsOfUnityOfSubsingleton (K : Type u) [Field K]
    [Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 K)] {d : ℕ} (hd : 2 ≤ d)
    (x : PaperLib.Algebra.KTheory.AlgebraicK2 (TauCeti.leavittAlgebra K d)) :
    ((roseAlgebraicK2EquivRootsOfUnityOfSubsingleton K hd x : Kˣ) ^ (d - 1)) = 1 :=
  (roseAlgebraicK2EquivRootsOfUnityOfSubsingleton K hd x).property

/-! ### Base-case and hypothesis-sharpness witnesses under standard Lean axioms -/

/-- Unconditional `d = 0` base case under standard Lean axioms: for every local commutative ring
`K` (in particular every field), `L_K(1, 0) ≅ K`, so `roseScalarK1Hom K 0 : Kˣ →* K₁(L_K(1, 0))` is
bijective. -/
theorem bijective_roseScalarK1Hom_zero (K : Type u) [CommRing K] [IsLocalRing K] :
    Function.Bijective (roseScalarK1Hom K 0) := by
  let eAlg : TauCeti.leavittAlgebra K 0 ≃ₐ[K] (TauCeti.RoseQuiver 0 → K) :=
    TauCeti.LeavittPathAlgebra.sinkOnlyAlgEquiv K
      (fun v ↦ by cases v; exact TauCeti.RoseQuiver.isSink_roseQuiver_zero)
  let ev : TauCeti.leavittAlgebra K 0 →+* K :=
    (Pi.evalRingHom (fun _ : TauCeti.RoseQuiver 0 ↦ K) TauCeti.RoseQuiver.vertex).comp
      eAlg.toRingHom
  have hev_alg : ev.comp (algebraMap K (TauCeti.leavittAlgebra K 0)) = RingHom.id K := by
    ext c
    change eAlg (algebraMap K (TauCeti.leavittAlgebra K 0) c) TauCeti.RoseQuiver.vertex = c
    rw [eAlg.commutes]
    rfl
  have halg_ev : (algebraMap K (TauCeti.leavittAlgebra K 0)).comp ev =
      RingHom.id (TauCeti.leavittAlgebra K 0) := by
    refine RingHom.ext fun x ↦ eAlg.injective ?_
    ext v
    cases v
    have hc := eAlg.commutes (eAlg x TauCeti.RoseQuiver.vertex)
    exact congrFun hc TauCeti.RoseQuiver.vertex
  let k1Map := TauCeti.AlgebraicK1.map (algebraMap K (TauCeti.leavittAlgebra K 0))
  let k1Inv := TauCeti.AlgebraicK1.map ev
  have hk1_bij : Function.Bijective k1Map := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨k1Inv y, ?_⟩⟩
    · have h := congrArg k1Inv hab
      simpa [k1Map, k1Inv, hev_alg] using h
    · simp [k1Map, k1Inv, halg_ev]
  rw [roseScalarK1Hom_eq_map_comp_ofUnits]
  exact hk1_bij.comp (TauCeti.AlgebraicK1.detEquivOfLocalRing K).symm.bijective

/-- Non-degeneracy witness under standard Lean axioms: `K₁(L_ℚ(1, 0))` is nontrivial. -/
theorem nontrivial_roseAlgebraicK1_rat_zero :
    Nontrivial (TauCeti.AlgebraicK1 (TauCeti.leavittAlgebra ℚ 0)) := by
  have hbij := bijective_roseScalarK1Hom_zero ℚ
  refine ⟨⟨roseScalarK1Hom ℚ 0 (Units.mk0 2 (by norm_num)),
    roseScalarK1Hom ℚ 0 1, fun h ↦ ?_⟩⟩
  have h21 : Units.mk0 (2 : ℚ) (by norm_num) = 1 := hbij.1 h
  have hval : (2 : ℚ) = 1 := congrArg Units.val h21
  norm_num at hval

private noncomputable def roseOneScalarEvalCKFamily (q : ℚˣ) :
    TauCeti.CuntzKriegerFamily (TauCeti.RoseQuiver 1) ℚ where
  vertex _ := 1
  realArrow _ := (q : ℚ)
  ghostArrow _ := ((q⁻¹ : ℚˣ) : ℚ)
  vertex_idem _ := IsIdempotentElem.one
  vertex_ortho {u v} h := absurd (Subsingleton.elim u v) h
  sum_vertex := by intro _; rw [Fintype.sum_unique]
  vertex_mul_realArrow _ := one_mul _
  realArrow_mul_vertex _ := mul_one _
  vertex_mul_ghostArrow _ := one_mul _
  ghostArrow_mul_vertex _ := mul_one _
  ck_one_diag _ := q.mul_inv
  ck_one_offDiag {u v v'} e f hef := by
    cases u; cases v; cases v'
    exact absurd ((TauCeti.RoseQuiver.starEquivFin 1).injective (Subsingleton.elim _ _)) hef
  ck_two u _ := by
    intro _; cases u
    have hbij := Fintype.sum_equiv (TauCeti.RoseQuiver.starEquivFin 1)
      (fun _ : _root_.Quiver.Star (TauCeti.RoseQuiver.vertex : TauCeti.RoseQuiver 1) ↦
        ((q⁻¹ : ℚˣ) : ℚ) * (q : ℚ))
      (fun _ : Fin 1 ↦ ((q⁻¹ : ℚˣ) : ℚ) * (q : ℚ))
      (fun _ ↦ rfl)
    rw [hbij, Fin.sum_univ_one, q.inv_mul]

/-- Hypothesis-sharpness witness under standard Lean axioms: dropping `2 ≤ d` to `d = 1` fails
surjectivity of `roseScalarK1Hom ℚ 1`, because `L_ℚ(1, 1) ≅ ℚ[T, T⁻¹]` contains the non-scalar
monomial unit `x₀` separated from scalars by evaluation homomorphisms `T ↦ 2` and `T ↦ 3`. -/
theorem not_surjective_roseScalarK1Hom_rat_one :
    ¬ Function.Surjective (roseScalarK1Hom ℚ 1) := by
  intro hsurj
  let x₀ : TauCeti.leavittAlgebra ℚ 1 :=
    TauCeti.LeavittPathAlgebra.realArrow ℚ (TauCeti.RoseQuiver.petal 0)
  let y₀ : TauCeti.leavittAlgebra ℚ 1 :=
    TauCeti.LeavittPathAlgebra.ghostArrow ℚ (TauCeti.RoseQuiver.petal 0)
  have hxy : x₀ * y₀ = 1 := TauCeti.LeavittPathAlgebra.rose_realArrow_mul_ghostArrow_self ℚ 1 0
  have hyx : y₀ * x₀ = 1 := by
    have hsum := TauCeti.LeavittPathAlgebra.sum_rose_ghostArrow_mul_realArrow ℚ 1
    rwa [Fin.sum_univ_one] at hsum
  let uT : (TauCeti.leavittAlgebra ℚ 1)ˣ := ⟨x₀, y₀, hxy, hyx⟩
  obtain ⟨c, hc⟩ := hsurj (TauCeti.AlgebraicK1.ofUnits _ uT)
  have heval : ∀ q : ℚˣ, (c : ℚ) = (q : ℚ) := fun q ↦ by
    let φ : TauCeti.leavittAlgebra ℚ 1 →ₐ[ℚ] ℚ :=
      TauCeti.LeavittPathAlgebra.lift ℚ (roseOneScalarEvalCKFamily q)
    have hmap := congrArg
      (PaperLib.Algebra.KTheory.AlgebraicK1.det ℚ ∘ TauCeti.AlgebraicK1.map φ.toRingHom) hc
    simp only [Function.comp_apply, roseScalarK1Hom_apply, TauCeti.AlgebraicK1.map_ofUnits,
      PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits] at hmap
    have hval : φ (algebraMap ℚ (TauCeti.leavittAlgebra ℚ 1) (c : ℚ)) = φ x₀ :=
      congrArg Units.val hmap
    rw [φ.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hval
    have hφx : φ x₀ = (q : ℚ) :=
      TauCeti.LeavittPathAlgebra.lift_realArrow ℚ (roseOneScalarEvalCKFamily q) _
    exact hval.trans hφx
  have h2 := heval (Units.mk0 2 (by norm_num))
  have h3 := heval (Units.mk0 3 (by norm_num))
  have h23 : (2 : ℚ) = 3 := h2.symm.trans h3
  norm_num at h23

end PaperLib.Algebra.KTheory

end
