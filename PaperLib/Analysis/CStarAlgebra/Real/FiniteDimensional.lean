module

public import PaperLib.Analysis.CStarAlgebra.Real.Basic
public import PaperLib.Analysis.Matrix.QuaternionicNorm
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import PaperLib.Algebra.DivisionRing.FrobeniusReal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Finite-Dimensional Simple Real $C^*$-Algebras and Wedderburn–Artin Classification

This module establishes the finite-dimensional structure theory for simple unital real
$C^*$-algebras under standard Lean axioms, culminating in the $*$-algebraic and isometric
Wedderburn–Artin classification over $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}[\mathbb{R}]$.

Specifically:
- **Quaternionic matrix real $C^*$-algebra (`CStarAlgebra.matrixQuatRealCStarAlgebra`):** square
  quaternionic matrices `Matrix n n ℍ[ℝ]` equipped with the scoped `ℓ²` operator norm
  (`Matrix.Norms.QuatL2Operator`) form a unital real $C^*$-algebra.
- **Kaplansky's star-projection lemma:** every idempotent `e` in a unital real $C^*$-algebra
  generates the same right ideal as a star-projection `p` and the same left ideal as a
  star-projection `q`, constructed explicitly via the invertible Kaplansky element
  `1 + (star e - e) * (e - star e)`.
- **Minimal star-projections and division corners:** every nontrivial finite-dimensional real
  $C^*$-algebra admits a nonzero star-projection `p` whose corner `p A p` is a division ring;
  combining this with Frobenius's theorem and positive-involution rigidity classifies every
  division corner as $*$-isomorphic to `ℝ`, `ℂ`, or `ℍ[ℝ]`, showing that every self-adjoint
  element of `p A p` is a real multiple of `p` and every element of the form `x * star x` or
  `star x * x` is a nonnegative real multiple of `p`.
- **Complete orthogonal decompositions and Wedderburn–Artin classification:** every
  finite-dimensional real $C^*$-algebra decomposes `1` as a finite sum of pairwise orthogonal
  nonzero star-projections with division corners; when `A` is moreover a simple ring, normalizing
  linking elements produces a full system of $*$-matrix units and yields both a real $*$-algebra
  isomorphism and an isometric real $*$-algebra isomorphism between `A` and
  `Matrix (Fin n) (Fin n) 𝕂` for `𝕂 ∈ {ℝ, ℂ, ℍ[ℝ]}`.

## Main declarations

- `CStarAlgebra.matrixQuatRealCStarAlgebra`
- `CStarAlgebra.RealCStarAlgebra.exists_isStarProjection_right_of_isIdempotentElem`
- `CStarAlgebra.RealCStarAlgebra.exists_isStarProjection_left_of_isIdempotentElem`
- `CStarAlgebra.RealCStarAlgebra.cornerRealCStarAlgebra`
- `CStarAlgebra.RealCStarAlgebra.exists_nonzero_starProjection_division_corner`
- `CStarAlgebra.RealCStarAlgebra.exists_starAlgEquiv_corner_real_complex_or_quaternion`
- `CStarAlgebra.RealCStarAlgebra.exists_real_smul_of_isSelfAdjoint_of_division_corner`
- `CStarAlgebra.RealCStarAlgebra.exists_nonneg_real_smul_mul_star_of_division_corner`
- `CStarAlgebra.RealCStarAlgebra.exists_complete_orthogonal_division_starProjections`
- `CStarAlgebra.RealCStarAlgebra.exists_starAlgEquiv_matrix_of_isSimpleRing`
- `CStarAlgebra.RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing`
- `CStarAlgebra.matrixFin2Real_simple_witness`
- `CStarAlgebra.matrixFin2Complex_simple_witness`
- `CStarAlgebra.matrixFin2Quaternion_simple_witness`

## References

* Bojan Kuzma, Sushil Singla, *Non-linear classification of finite-dimensional simple
  C^*-algebras*, arXiv:2407.21582 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion

namespace CStarAlgebra

/-! ### Quaternionic Matrix Real $C^*$-Algebra -/

section MatrixQuat

open scoped Matrix.Norms.QuatL2Operator

/-- Square quaternionic matrices `Matrix n n ℍ[ℝ]` equipped with the scoped `ℓ²` operator norm
(`Matrix.Norms.QuatL2Operator`) form a unital real $C^*$-algebra. -/
@[expose, instance_reducible]
noncomputable def matrixQuatRealCStarAlgebra {n : Type*} [Fintype n] [DecidableEq n] :
    RealCStarAlgebra (Matrix n n ℍ[ℝ]) where
  toNormedRing := Matrix.instQuatL2OpNormedRing
  toStarRing := inferInstance
  toCompleteSpace := inferInstance
  toCStarRing := Matrix.instQuatL2OpCStarRing
  toNormedAlgebra := Matrix.instQuatL2OpNormedAlgebra
  toStarModule := ⟨fun r A ↦ Matrix.ext fun i j ↦ by simp [Matrix.star_apply, star_smul]⟩
  norm_sq_le_norm_star_mul_self_add A B := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.quatL2OpNorm_sq_le_norm_conjTranspose_mul_self_add A B

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] CStarAlgebra.matrixQuatRealCStarAlgebra

end MatrixQuat

/-! ### Kaplansky's Star-Projection Lemma -/

section Kaplansky

variable {A : Type*} [RealCStarAlgebra A]

/-- **Kaplansky's right-ideal star-projection lemma**: for every idempotent `e` in a unital real
$C^*$-algebra, there exists a star-projection `p` with `p * e = e` and `e * p = p` (so
`p A = e A`). -/
theorem RealCStarAlgebra.exists_isStarProjection_right_of_isIdempotentElem
    {e : A} (he : IsIdempotentElem e) :
    ∃ p : A, IsStarProjection p ∧ p * e = e ∧ e * p = p := by
  let u : A := 1 + (star e - e) * (e - star e)
  have hu : IsUnit u := RealCStarAlgebra.isUnit_one_add_sub_star_mul_sub e
  let v : A := Ring.inverse u
  have huv : u * v = 1 := Ring.mul_inverse_cancel u hu
  have hvu : v * u = 1 := Ring.inverse_mul_cancel u hu
  have hse_idem : star e * star e = star e := by
    rw [← star_mul, he.eq]
  have hu_expand : u = 1 + star e * e - star e - e + e * star e := by
    simp only [u, sub_mul, mul_sub, hse_idem, he.eq]
    abel
  have heu : e * u = e * star e * e := by
    rw [hu_expand]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, he.eq]
    abel
  have hue : u * e = e * star e * e := by
    rw [hu_expand]
    simp only [add_mul, sub_mul, one_mul, mul_assoc, he.eq]
    abel
  have hcomm_eu : e * u = u * e := heu.trans hue.symm
  have hu_sa : star u = u := by
    simp only [u, star_add, star_one, star_mul, star_sub, star_star]
  have hv_sa : star v = v := by
    have h1 : u * star v = 1 := by
      calc u * star v = star u * star v := by rw [hu_sa]
        _ = star (v * u) := (star_mul v u).symm
        _ = star (1 : A) := by rw [hvu]
        _ = 1 := star_one A
    calc star v = 1 * star v := (one_mul _).symm
      _ = (v * u) * star v := by rw [hvu]
      _ = v * (u * star v) := mul_assoc _ _ _
      _ = v := by rw [h1, mul_one]
  have hcomm_ev : e * v = v * e := by
    calc e * v = (v * u) * (e * v) := by rw [hvu, one_mul]
      _ = v * (u * e) * v := by simp only [mul_assoc]
      _ = v * (e * u) * v := by rw [hcomm_eu]
      _ = v * e * (u * v) := by simp only [mul_assoc]
      _ = v * e := by rw [huv, mul_one]
  have hcomm_sev : star e * v = v * star e := by
    have h := congrArg star hcomm_ev
    simpa [star_mul, hv_sa] using h.symm
  let p : A := e * star e * v
  have hp_sa : IsSelfAdjoint p := by
    change star (e * star e * v) = e * star e * v
    rw [star_mul, star_mul, star_star, hv_sa, mul_assoc, ← mul_assoc v e, ← hcomm_ev,
      mul_assoc e v, ← hcomm_sev, ← mul_assoc]
  have hep : e * p = p := by
    simp only [p, ← mul_assoc, he.eq]
  have hpe : p * e = e := by
    calc p * e = e * star e * (v * e) := by simp only [p, mul_assoc]
      _ = e * star e * (e * v) := by rw [hcomm_ev]
      _ = (e * star e * e) * v := by simp only [mul_assoc]
      _ = (e * u) * v := by rw [heu]
      _ = e * (u * v) := mul_assoc _ _ _
      _ = e := by rw [huv, mul_one]
  have hp_idem : IsIdempotentElem p := by
    change p * p = p
    calc p * p = p * (e * star e * v) := rfl
      _ = (p * e) * star e * v := by simp only [mul_assoc]
      _ = e * star e * v := by rw [hpe]
  exact ⟨p, ⟨hp_idem, hp_sa⟩, hpe, hep⟩

/-- **Kaplansky's left-ideal star-projection lemma**: for every idempotent `e` in a unital real
$C^*$-algebra, there exists a star-projection `q` with `q * e = q` and `e * q = e` (so
`A q = A e`). -/
theorem RealCStarAlgebra.exists_isStarProjection_left_of_isIdempotentElem
    {e : A} (he : IsIdempotentElem e) :
    ∃ q : A, IsStarProjection q ∧ q * e = q ∧ e * q = e := by
  have hse : IsIdempotentElem (star e) := by
    change star e * star e = star e
    rw [← star_mul, he.eq]
  obtain ⟨q, hq, hq1, hq2⟩ :=
    RealCStarAlgebra.exists_isStarProjection_right_of_isIdempotentElem hse
  refine ⟨q, hq, ?_, ?_⟩
  · have h := congrArg star hq2
    simpa [star_mul, star_star, hq.isSelfAdjoint.star_eq] using h
  · have h := congrArg star hq1
    simpa [star_mul, star_star, hq.isSelfAdjoint.star_eq] using h

end Kaplansky

/-! ### Corners, Minimal Star-Projections, and Division Corners -/

section Corners

/-- The corner `p A p` of a unital real $C^*$-algebra `A` at a star-projection `p` inherits a
unital real $C^*$-algebra structure with identity `p`. Provided as an explicit constructor rather
than a global instance to avoid orphan instances on `IsIdempotentElem.Corner`. -/
@[expose, instance_reducible]
noncomputable def RealCStarAlgebra.cornerRealCStarAlgebra {A : Type*} [RealCStarAlgebra A]
    {p : A} (hp : IsStarProjection p) : RealCStarAlgebra hp.isIdempotentElem.Corner :=
  let he := hp.isIdempotentElem
  let hclosed : IsClosed (Subsemigroup.corner p : Set A) := by
    have hset : (Subsemigroup.corner p : Set A) =
        {x : A | p * x = x} ∩ {x : A | x * p = x} := by
      ext x
      exact Subsemigroup.mem_corner_iff he
    rw [hset]
    exact (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
  let hstar_mem : ∀ x : he.Corner, star x.val ∈ Subsemigroup.corner p := fun x ↦ by
    rw [Subsemigroup.mem_corner_iff he]
    have hx := (Subsemigroup.mem_corner_iff he).mp x.property
    refine ⟨?_, ?_⟩
    · calc p * star x.val = star p * star x.val := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (x.val * p) := (star_mul x.val p).symm
        _ = star x.val := by rw [hx.2]
    · calc star x.val * p = star x.val * star p := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (p * x.val) := (star_mul p x.val).symm
        _ = star x.val := by rw [hx.1]
  let hNR : NormedRing he.Corner :=
    { (inferInstance : Ring he.Corner) with
      norm := fun x ↦ ‖x.val‖
      dist := fun x y ↦ dist x.val y.val
      dist_self := fun x ↦ dist_self x.val
      dist_comm := fun x y ↦ dist_comm x.val y.val
      dist_triangle := fun x y z ↦ dist_triangle x.val y.val z.val
      edist_dist := fun x y ↦ edist_dist x.val y.val
      eq_of_dist_eq_zero := fun h ↦ Subtype.ext (eq_of_dist_eq_zero h)
      dist_eq := fun x y ↦ by
        rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
        rfl
      norm_mul_le := fun x y ↦ norm_mul_le x.val y.val }
  let hSR : StarRing he.Corner :=
    { star := fun x ↦ ⟨star x.val, hstar_mem x⟩
      star_involutive := fun x ↦ Subtype.ext (star_star x.val)
      star_mul := fun x y ↦ Subtype.ext (star_mul x.val y.val)
      star_add := fun x y ↦ Subtype.ext (star_add x.val y.val) }
  let hCS : CompleteSpace he.Corner := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have huA : CauchySeq (fun n ↦ (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete huA
    have ha_mem : a ∈ Subsemigroup.corner p :=
      hclosed.mem_of_tendsto ha (Filter.Eventually.of_forall fun n ↦ (u n).property)
    let lim : he.Corner := ⟨a, ha_mem⟩
    refine ⟨lim, ?_⟩
    rw [Metric.tendsto_atTop] at ha ⊢
    exact ha
  let hCSR : CStarRing he.Corner :=
    { norm_mul_self_le := fun x ↦ (CStarRing.norm_star_mul_self (x := x.val)).symm.le }
  let hNA : NormedAlgebra ℝ he.Corner :=
    { (inferInstance : Algebra ℝ he.Corner) with
      norm_smul_le := fun r x ↦ norm_smul_le r x.val }
  let hSM : StarModule ℝ he.Corner :=
    { star_smul := fun r x ↦ Subtype.ext (star_smul r x.val) }
  { toNormedRing := hNR
    toStarRing := hSR
    toCompleteSpace := hCS
    toCStarRing := hCSR
    toNormedAlgebra := hNA
    toStarModule := hSM
    norm_sq_le_norm_star_mul_self_add := fun a b ↦
      RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add a.val b.val }

private lemma star_mul_self_ne_zero {A : Type*} [RealCStarAlgebra A] {a : A} (ha : a ≠ 0) :
    star a * a ≠ 0 := by
  intro h0
  have hnorm : ‖a‖ * ‖a‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
  exact ha (norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))

private lemma mul_star_self_ne_zero {A : Type*} [RealCStarAlgebra A] {a : A} (ha : a ≠ 0) :
    a * star a ≠ 0 := by
  simpa [star_star] using star_mul_self_ne_zero (a := star a) (by simpa using ha)

@[instance_reducible]
private noncomputable def divisionRingOfForallIsUnit {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ x : R, x ≠ 0 → IsUnit x) : DivisionRing R where
  inv := Ring.inverse
  exists_pair_ne := exists_pair_ne R
  mul_inv_cancel x hx := Ring.mul_inverse_cancel x (h x hx)
  inv_zero := Ring.inverse_zero R
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

private lemma forall_isUnit_of_left_inv {R : Type*} [Ring R] [Nontrivial R]
    (hleft : ∀ x : R, x ≠ 0 → ∃ y : R, y * x = 1) (x : R) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨y, hyx⟩ := hleft x hx
  have hy : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hyx
    exact zero_ne_one hyx
  obtain ⟨z, hzy⟩ := hleft y hy
  have hxz : x = z := by
    calc x = 1 * x := (one_mul x).symm
      _ = (z * y) * x := by rw [hzy]
      _ = z * (y * x) := mul_assoc _ _ _
      _ = z := by rw [hyx, mul_one]
  exact ⟨⟨x, y, hxz ▸ hzy, hyx⟩, rfl⟩

/-- Every nontrivial finite-dimensional unital real $C^*$-algebra contains a nonzero
star-projection `p` whose corner `p A p` is a division ring (every nonzero element is a unit). -/
theorem RealCStarAlgebra.exists_nonzero_starProjection_division_corner
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A] [Nontrivial A] :
    ∃ (p : A) (hp : IsStarProjection p), p ≠ 0 ∧
      ∀ x : hp.isIdempotentElem.Corner, x ≠ 0 → IsUnit x := by
  have : IsArtinianRing A := isArtinian_of_tower ℝ (inferInstance : IsArtinian ℝ A)
  have hne : ({I : Ideal A | I ≠ ⊥}).Nonempty := ⟨⊤, top_ne_bot⟩
  obtain ⟨L, hL_ne, hL_min⟩ :=
    (wellFounded_lt (α := Ideal A)).has_min {I : Ideal A | I ≠ ⊥} hne
  have hL_atom : ∀ I : Ideal A, I ≤ L → I = ⊥ ∨ I = L := fun I hIL ↦ by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · exact Or.inr ((eq_or_lt_of_le hIL).resolve_right (hL_min I hI))
  obtain ⟨a, haL, ha0⟩ : ∃ a ∈ L, a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hL_ne
    exact le_antisymm (fun x hx ↦ hall x hx) bot_le
  let x : A := star a * a
  have hxL : x ∈ L := L.mul_mem_left (star a) haL
  have hx0 : x ≠ 0 := star_mul_self_ne_zero ha0
  have hxx0 : x * x ≠ 0 := by
    have hsa : star x = x := (IsSelfAdjoint.star_mul_self a).star_eq
    simpa [hsa] using star_mul_self_ne_zero hx0
  let M : Ideal A := Submodule.map (LinearMap.mulRight A x) L
  have hML : M ≤ L := by
    rintro _ ⟨b, _, rfl⟩
    exact L.mul_mem_left b hxL
  have hM_ne : M ≠ ⊥ := fun h0 ↦ hxx0 <| by
    have hmem : x * x ∈ M := ⟨x, hxL, rfl⟩
    rw [h0] at hmem
    exact hmem
  have hM_eq : M = L := (hL_atom M hML).resolve_left hM_ne
  have hxM : x ∈ M := hM_eq ▸ hxL
  obtain ⟨e, heL, hex⟩ := hxM
  change e * x = x at hex
  let K : Ideal A :=
    { carrier := {y : A | y ∈ L ∧ y * x = 0}
      add_mem' := fun hy hz ↦ ⟨L.add_mem hy.1 hz.1, by rw [add_mul, hy.2, hz.2, add_zero]⟩
      zero_mem' := ⟨L.zero_mem, zero_mul x⟩
      smul_mem' := fun r y hy ↦ ⟨L.mul_mem_left r hy.1, by
        change (r * y) * x = 0
        rw [mul_assoc, hy.2, mul_zero]⟩ }
  have hKL : K ≤ L := fun _ hy ↦ hy.1
  have hK_ne : K ≠ L := fun hEq ↦ hxx0 ((hEq ▸ hxL).2)
  have hK_bot : K = ⊥ := (hL_atom K hKL).resolve_right hK_ne
  have he_idem : IsIdempotentElem e := by
    have hmem : e * e - e ∈ K := by
      refine ⟨L.sub_mem (L.mul_mem_left e heL) heL, ?_⟩
      rw [sub_mul, mul_assoc, hex, hex, sub_self]
    rw [hK_bot] at hmem
    exact sub_eq_zero.mp hmem
  have he0 : e ≠ 0 := fun h0 ↦ hx0 (by rw [← hex, h0, zero_mul])
  obtain ⟨p, hp, hpe, hep⟩ :=
    RealCStarAlgebra.exists_isStarProjection_left_of_isIdempotentElem he_idem
  have hp0 : p ≠ 0 := fun h0 ↦ he0 (by rw [← hep, h0, mul_zero])
  have hpL : p ∈ L := hpe ▸ L.mul_mem_left p heL
  have : Nontrivial hp.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ hp0 (congrArg Subtype.val h)⟩⟩
  refine ⟨p, hp, hp0, forall_isUnit_of_left_inv fun y hy ↦ ?_⟩
  have hy0 : y.val ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
  have hyL : y.val ∈ L := by
    have hyp : y.val * p = y.val :=
      ((Subsemigroup.mem_corner_iff hp.isIdempotentElem).mp y.property).2
    rw [← hyp]
    exact L.mul_mem_left y.val hpL
  let Iy : Ideal A := Submodule.span A {y.val}
  have hIyL : Iy ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyL)
  have hIy_ne : Iy ≠ ⊥ := fun h0 ↦ hy0 <| by
    have hmem : y.val ∈ Iy := Submodule.subset_span (Set.mem_singleton y.val)
    rw [h0] at hmem
    exact hmem
  have hIy_eq : Iy = L := (hL_atom Iy hIyL).resolve_left hIy_ne
  have hpIy : p ∈ Iy := hIy_eq ▸ hpL
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hpIy
  change r * y.val = p at hr
  refine ⟨hp.isIdempotentElem.compress r, Subtype.ext ?_⟩
  have hpy : p * y.val = y.val :=
    ((Subsemigroup.mem_corner_iff hp.isIdempotentElem).mp y.property).1
  calc (hp.isIdempotentElem.compress r * y).val
      = (p * r * p) * y.val := by
        rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
    _ = p * (r * (p * y.val)) := by simp only [mul_assoc]
    _ = p * (r * y.val) := by rw [hpy]
    _ = p * p := by rw [hr]
    _ = p := hp.isIdempotentElem.eq

/-- Every division corner `p A p` of a finite-dimensional real $C^*$-algebra is $*$-isomorphic as
an $\mathbb{R}$-$*$-algebra to `ℝ`, `ℂ`, or `ℍ[ℝ]`. -/
theorem RealCStarAlgebra.exists_starAlgEquiv_corner_real_complex_or_quaternion
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hdiv : ∀ x : hp.isIdempotentElem.Corner, x ≠ 0 → IsUnit x) :
    let _ := cornerRealCStarAlgebra hp
    Nonempty (hp.isIdempotentElem.Corner ≃⋆ₐ[ℝ] ℝ) ∨
    Nonempty (hp.isIdempotentElem.Corner ≃⋆ₐ[ℝ] ℂ) ∨
    Nonempty (hp.isIdempotentElem.Corner ≃⋆ₐ[ℝ] ℍ[ℝ]) := by
  let : RealCStarAlgebra hp.isIdempotentElem.Corner := cornerRealCStarAlgebra hp
  have : Nontrivial hp.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ hp0 (congrArg Subtype.val h)⟩⟩
  let : DivisionRing hp.isIdempotentElem.Corner := divisionRingOfForallIsUnit hdiv
  have : FiniteDimensional ℝ hp.isIdempotentElem.Corner :=
    (hp.isIdempotentElem.cornerLinearEquivCornerSubmodule (R := ℝ)).symm.finiteDimensional
  exact DivisionRing.exists_starAlgEquiv_real_complex_or_quaternion
    hp.isIdempotentElem.Corner fun a b hab ↦
      star_mul_self_add_star_mul_self_eq_zero hab

/-- Every self-adjoint element in a division corner `p A p` of a finite-dimensional real
$C^*$-algebra is a real scalar multiple of `p`. -/
theorem RealCStarAlgebra.exists_real_smul_of_isSelfAdjoint_of_division_corner
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hdiv : ∀ x : hp.isIdempotentElem.Corner, x ≠ 0 → IsUnit x)
    {x : A} (hx : p * x * p = x) (hsa : IsSelfAdjoint x) :
    ∃ r : ℝ, x = r • p := by
  let : RealCStarAlgebra hp.isIdempotentElem.Corner := cornerRealCStarAlgebra hp
  let xc : hp.isIdempotentElem.Corner := ⟨x, ⟨x, hx⟩⟩
  have hxsa : star xc = xc := Subtype.ext hsa.star_eq
  suffices h : ∃ r : ℝ, xc = r • (1 : hp.isIdempotentElem.Corner) by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, congrArg Subtype.val hr⟩
  rcases exists_starAlgEquiv_corner_real_complex_or_quaternion hp hp0 hdiv with
    hR | hC | hH
  · obtain ⟨θ⟩ := hR
    refine ⟨θ xc, ?_⟩
    apply EquivLike.injective θ
    rw [map_smul, map_one, smul_eq_mul, mul_one]
  · obtain ⟨θ⟩ := hC
    have hstar : star (θ xc) = θ xc := by rw [← map_star, hxsa]
    have him : (θ xc).im = 0 := by
      have h := congrArg Complex.im hstar
      simp only [RCLike.star_def, Complex.conj_im] at h
      linarith
    refine ⟨(θ xc).re, ?_⟩
    apply EquivLike.injective θ
    rw [map_smul, map_one]
    apply Complex.ext <;> simp [him]
  · obtain ⟨θ⟩ := hH
    have hstar : star (θ xc) = θ xc := by rw [← map_star, hxsa]
    have hI : (θ xc).imI = 0 := by
      have h := congrArg QuaternionAlgebra.imI hstar
      simp only [QuaternionAlgebra.imI_star] at h
      linarith
    have hJ : (θ xc).imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hstar
      simp only [QuaternionAlgebra.imJ_star] at h
      linarith
    have hK : (θ xc).imK = 0 := by
      have h := congrArg QuaternionAlgebra.imK hstar
      simp only [QuaternionAlgebra.imK_star] at h
      linarith
    refine ⟨(θ xc).re, ?_⟩
    apply EquivLike.injective θ
    rw [map_smul, map_one]
    ext <;> simp [hI, hJ, hK]

/-- For any element `x` in a division corner `p A p` of a finite-dimensional real $C^*$-algebra,
`x * star x` is a nonnegative real multiple of `p`, strictly positive when `x ≠ 0`. -/
theorem RealCStarAlgebra.exists_nonneg_real_smul_mul_star_of_division_corner
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hdiv : ∀ x : hp.isIdempotentElem.Corner, x ≠ 0 → IsUnit x)
    {x : A} (hx : p * x * p = x) :
    ∃ r : ℝ, 0 ≤ r ∧ (x ≠ 0 → 0 < r) ∧ x * star x = r • p := by
  have hmul_corner : p * (x * star x) * p = x * star x := by
    have hpx : p * x = x := by
      calc p * x = p * (p * x * p) := by rw [hx]
        _ = (p * p) * x * p := by simp only [mul_assoc]
        _ = p * x * p := by rw [hp.isIdempotentElem.eq]
        _ = x := hx
    have hsxp : star x * p = star x := by
      calc star x * p = star x * star p := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (p * x) := (star_mul p x).symm
        _ = star x := by rw [hpx]
    calc p * (x * star x) * p = (p * x) * (star x * p) := by simp only [mul_assoc]
      _ = x * star x := by rw [hpx, hsxp]
  obtain ⟨r, hr⟩ := exists_real_smul_of_isSelfAdjoint_of_division_corner hp hp0 hdiv
    hmul_corner (IsSelfAdjoint.mul_star_self x)
  have hr_nonneg : 0 ≤ r := by
    by_contra hneg
    push Not at hneg
    set s : ℝ := Real.sqrt (-r)
    have hs2 : s * s = -r := Real.mul_self_sqrt (by linarith)
    have hsum : star (star x) * star x + star (s • p) * (s • p) = 0 := by
      rw [star_star, hr, star_smul, star_trivial, hp.isSelfAdjoint.star_eq,
        smul_mul_smul_comm, hp.isIdempotentElem.eq, hs2, ← add_smul, add_neg_cancel, zero_smul]
    have hs0 : s • p = 0 := (star_mul_self_add_star_mul_self_eq_zero hsum).2
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    exact hp0 ((smul_eq_zero.mp hs0).resolve_left hs_pos.ne')
  refine ⟨r, hr_nonneg, fun hx0 ↦ lt_of_le_of_ne hr_nonneg fun h0 ↦ ?_, hr⟩
  rw [← h0, zero_smul] at hr
  exact mul_star_self_ne_zero hx0 hr

end Corners

/-! ### Orthogonal Decompositions and Wedderburn–Artin Classification -/

section Classification

private lemma finrank_corner_one_sub_lt {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Module.finrank ℝ hp.one_sub.isIdempotentElem.Corner < Module.finrank ℝ A := by
  let hq := hp.one_sub.isIdempotentElem
  have heq : Module.finrank ℝ hq.Corner =
      Module.finrank ℝ (TauCeti.cornerSubmodule ℝ (1 - p) (1 - p)) :=
    (hq.cornerLinearEquivCornerSubmodule (R := ℝ)).finrank_eq
  rw [heq]
  refine Submodule.finrank_lt ?_
  intro htop
  have hmem : p ∈ TauCeti.cornerSubmodule ℝ (1 - p) (1 - p) := by
    rw [htop]
    trivial
  have h1 : (1 - p) * p = p := TauCeti.mul_eq_self_of_mem_cornerSubmodule hq hmem
  rw [hp.one_sub_mul_self] at h1
  exact hp0 h1.symm

private lemma exists_complete_orthogonal_division_aux :
    ∀ (d : ℕ) (A : Type*) [RealCStarAlgebra A] [FiniteDimensional ℝ A],
      Module.finrank ℝ A ≤ d →
      ∃ (n : ℕ) (p : Fin n → A) (hp : ∀ i, IsStarProjection (p i)),
        (∀ i, p i ≠ 0) ∧
        (∀ i j, i ≠ j → p i * p j = 0) ∧
        ∑ i, p i = 1 ∧
        ∀ i (x : (hp i).isIdempotentElem.Corner), x ≠ 0 → IsUnit x
  | 0, A, _, _, hd => by
      have h0 : Module.finrank ℝ A = 0 := Nat.le_zero.mp hd
      have : Subsingleton A := Module.finrank_zero_iff.mp h0
      exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        Subsingleton.elim _ _, fun i ↦ i.elim0⟩
  | d + 1, A, _, _, hd => by
      by_cases hsub : Subsingleton A
      · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          Subsingleton.elim _ _, fun i ↦ i.elim0⟩
      have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨p₀, hp₀, hp₀_ne, hdiv₀⟩ :=
        RealCStarAlgebra.exists_nonzero_starProjection_division_corner (A := A)
      let q : A := 1 - p₀
      have hq : IsStarProjection q := hp₀.one_sub
      let : RealCStarAlgebra hq.isIdempotentElem.Corner :=
        RealCStarAlgebra.cornerRealCStarAlgebra hq
      have : FiniteDimensional ℝ hq.isIdempotentElem.Corner :=
        (hq.isIdempotentElem.cornerLinearEquivCornerSubmodule (R := ℝ)).symm.finiteDimensional
      have hlt : Module.finrank ℝ hq.isIdempotentElem.Corner ≤ d :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (finrank_corner_one_sub_lt hp₀ hp₀_ne) hd)
      obtain ⟨m, r, hr, hr_ne, hr_orth, hr_sum, hr_div⟩ :=
        exists_complete_orthogonal_division_aux d hq.isIdempotentElem.Corner hlt
      let p : Fin (m + 1) → A := Fin.cons p₀ (fun j ↦ (r j).val)
      have hp : ∀ i, IsStarProjection (p i) := fun i ↦
        Fin.cases hp₀ (fun j ↦ ⟨congrArg Subtype.val (hr j).isIdempotentElem.eq,
          congrArg Subtype.val (hr j).isSelfAdjoint.star_eq⟩) i
      have hp_ne : ∀ i, p i ≠ 0 := fun i ↦
        Fin.cases hp₀_ne (fun j h0 ↦ hr_ne j (Subtype.ext h0)) i
      have hqp : ∀ j : Fin m, q * (r j).val = (r j).val ∧ (r j).val * q = (r j).val := fun j ↦
        (Subsemigroup.mem_corner_iff hq.isIdempotentElem).mp (r j).property
      have hp_orth : ∀ i j, i ≠ j → p i * p j = 0 := fun i j hij ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd rfl hij
        · simp only [p, Fin.cons_zero, Fin.cons_succ]
          calc p₀ * (r j').val = p₀ * (q * (r j').val) := by rw [(hqp j').1]
            _ = (p₀ * (1 - p₀)) * (r j').val := by rw [← mul_assoc]
            _ = 0 := by rw [hp₀.mul_one_sub_self, zero_mul]
        · simp only [p, Fin.cons_zero, Fin.cons_succ]
          calc (r i').val * p₀ = ((r i').val * q) * p₀ := by rw [(hqp i').2]
            _ = (r i').val * ((1 - p₀) * p₀) := by rw [mul_assoc]
            _ = 0 := by rw [hp₀.one_sub_mul_self, mul_zero]
        · have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          simpa [p] using congrArg Subtype.val (hr_orth i' j' hne)
      have hp_sum : ∑ i, p i = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [p, Fin.cons_zero, Fin.cons_succ]
        have hsum_r : ∑ j : Fin m, (r j).val = q := by
          have hval : (∑ j : Fin m, r j).val = ∑ j : Fin m, (r j).val := by
            let f : hq.isIdempotentElem.Corner →+ A :=
              { toFun := Subtype.val
                map_zero' := rfl
                map_add' := fun _ _ ↦ rfl }
            exact map_sum f r Finset.univ
          rw [← hval, hr_sum]
          rfl
        rw [hsum_r]
        simp [q]
      have hp_div : ∀ i (x : (hp i).isIdempotentElem.Corner), x ≠ 0 → IsUnit x := fun i ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact hdiv₀
        · intro x hx
          have hpj : p j.succ = (r j).val := rfl
          have hx_lr : (r j).val * x.val = x.val ∧ x.val * (r j).val = x.val := by
            have h := (Subsemigroup.mem_corner_iff (hp j.succ).isIdempotentElem).mp x.property
            exact ⟨hpj ▸ h.1, hpj ▸ h.2⟩
          have hx_q : x.val ∈ Subsemigroup.corner q := by
            rw [Subsemigroup.mem_corner_iff hq.isIdempotentElem]
            refine ⟨?_, ?_⟩
            · calc q * x.val = q * ((r j).val * x.val) := by rw [hx_lr.1]
                _ = (q * (r j).val) * x.val := (mul_assoc _ _ _).symm
                _ = (r j).val * x.val := by rw [(hqp j).1]
                _ = x.val := hx_lr.1
            · calc x.val * q = (x.val * (r j).val) * q := by rw [hx_lr.2]
                _ = x.val * ((r j).val * q) := mul_assoc _ _ _
                _ = x.val * (r j).val := by rw [(hqp j).2]
                _ = x.val := hx_lr.2
          let xB : hq.isIdempotentElem.Corner := ⟨x.val, hx_q⟩
          have hxB_mem : xB ∈ Subsemigroup.corner (r j) := by
            rw [Subsemigroup.mem_corner_iff (hr j).isIdempotentElem]
            exact ⟨Subtype.ext hx_lr.1, Subtype.ext hx_lr.2⟩
          let xC : (hr j).isIdempotentElem.Corner := ⟨xB, hxB_mem⟩
          have hxC_ne : xC ≠ 0 := fun h0 ↦ hx (Subtype.ext (congrArg (fun z ↦ z.val.val) h0))
          obtain ⟨u, hu⟩ := hr_div j xC hxC_ne
          let invC : (hr j).isIdempotentElem.Corner := (u⁻¹ : _ˣ)
          have hinv_mem : invC.val.val ∈ Subsemigroup.corner (p j.succ) := by
            rw [Subsemigroup.mem_corner_iff (hp j.succ).isIdempotentElem]
            have hlr := (Subsemigroup.mem_corner_iff (hr j).isIdempotentElem).mp invC.property
            exact ⟨congrArg Subtype.val hlr.1, congrArg Subtype.val hlr.2⟩
          let y : (hp j.succ).isIdempotentElem.Corner := ⟨invC.val.val, hinv_mem⟩
          have hxy : x * y = 1 := Subtype.ext <| by
            have h1 : (xC * invC).val.val = (r j).val := by
              have h := congrArg (fun z : (hr j).isIdempotentElem.Corner ↦ z.val.val) u.mul_inv
              simpa [invC, hu] using h
            exact h1.trans hpj.symm
          have hyx : y * x = 1 := Subtype.ext <| by
            have h1 : (invC * xC).val.val = (r j).val := by
              have h := congrArg (fun z : (hr j).isIdempotentElem.Corner ↦ z.val.val) u.inv_mul
              simpa [invC, hu] using h
            exact h1.trans hpj.symm
          exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩
      exact ⟨m + 1, p, hp, hp_ne, hp_orth, hp_sum, hp_div⟩

/-- Every finite-dimensional unital real $C^*$-algebra admits a finite complete orthogonal family
of nonzero star-projections whose corners are division rings. -/
theorem RealCStarAlgebra.exists_complete_orthogonal_division_starProjections
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A] :
    ∃ (n : ℕ) (p : Fin n → A) (hp : ∀ i, IsStarProjection (p i)),
      (∀ i, p i ≠ 0) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧
      ∑ i, p i = 1 ∧
      ∀ i (x : (hp i).isIdempotentElem.Corner), x ≠ 0 → IsUnit x :=
  exists_complete_orthogonal_division_aux (Module.finrank ℝ A) A le_rfl

private lemma exists_mul_between_projections {A : Type*} [Ring A] [IsSimpleRing A]
    {p q : A} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ v : A, p * v * q ≠ 0 := by
  by_contra h
  push Not at h
  let S : Set A := {x : A | ∀ a b : A, p * a * x * b = 0}
  have h0 : (0 : A) ∈ S := fun a b ↦ by simp
  have hadd : ∀ {x y : A}, x ∈ S → y ∈ S → x + y ∈ S := fun {x y} hx hy a b ↦ by
    rw [mul_add, add_mul, hx a b, hy a b, add_zero]
  have hneg : ∀ {x : A}, x ∈ S → -x ∈ S := fun {x} hx a b ↦ by
    rw [mul_neg, neg_mul, hx a b, neg_zero]
  have hml : ∀ {r x : A}, x ∈ S → r * x ∈ S := fun {r x} hx a b ↦ by
    simpa [mul_assoc] using hx (a * r) b
  have hmr : ∀ {x r : A}, x ∈ S → x * r ∈ S := fun {x r} hx a b ↦ by
    simpa [mul_assoc] using hx a (r * b)
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk' S h0 hadd hneg hml hmr
  have hqJ : q ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    intro a b
    rw [h a, zero_mul]
  have h1J : (1 : A) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hq hqJ
  rw [TwoSidedIdeal.mem_mk'] at h1J
  have hp0 : p * 1 * 1 * 1 = 0 := h1J 1 1
  simp only [mul_one] at hp0
  exact hp hp0

private lemma exists_starMatrixUnits_of_isSimpleRing
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A] [IsSimpleRing A]
    {n : ℕ} [NeZero n] {p : Fin n → A} (hp : ∀ i, IsStarProjection (p i))
    (hp_ne : ∀ i, p i ≠ 0) (hp_orth : ∀ i j, i ≠ j → p i * p j = 0)
    (hp_div : ∀ i (x : (hp i).isIdempotentElem.Corner), x ≠ 0 → IsUnit x) :
    ∃ e : Fin n → Fin n → A,
      (∀ i, e i i = p i) ∧
      (∀ i j, star (e i j) = e j i) ∧
      (∀ i j k l, e i j * e k l = if j = k then e i l else 0) := by
  have hw_ex : ∀ i : Fin n, ∃ w : A,
      p 0 * w = w ∧ w * p i = w ∧ w * star w = p 0 ∧ star w * w = p i := by
    intro i
    obtain ⟨v, hv⟩ := exists_mul_between_projections (hp_ne 0) (hp_ne i)
    set u : A := p 0 * v * p i
    have hpu : p 0 * u = u := by
      simp only [u, ← mul_assoc, (hp 0).isIdempotentElem.eq]
    have hup : u * p i = u := by
      simp only [u, mul_assoc, (hp i).isIdempotentElem.eq]
    have hsu_p0 : star u * p 0 = star u := by
      calc star u * p 0 = star u * star (p 0) := by rw [(hp 0).isSelfAdjoint.star_eq]
        _ = star (p 0 * u) := (star_mul _ _).symm
        _ = star u := by rw [hpu]
    have huu_corner : p 0 * (u * star u) * p 0 = u * star u := by
      calc p 0 * (u * star u) * p 0 = (p 0 * u) * (star u * p 0) := by simp only [mul_assoc]
        _ = u * star u := by rw [hpu, hsu_p0]
    obtain ⟨r, hr⟩ := RealCStarAlgebra.exists_real_smul_of_isSelfAdjoint_of_division_corner
      (hp 0) (hp_ne 0) (hp_div 0) huu_corner (IsSelfAdjoint.mul_star_self u)
    have hr_pos : 0 < r := by
      by_contra hle
      push Not at hle
      set s : ℝ := Real.sqrt (-r)
      have hs2 : s * s = -r := Real.mul_self_sqrt (by linarith)
      have hsum : star (star u) * star u + star (s • p 0) * (s • p 0) = 0 := by
        rw [star_star, hr, star_smul, star_trivial, (hp 0).isSelfAdjoint.star_eq,
          smul_mul_smul_comm, (hp 0).isIdempotentElem.eq, hs2, ← add_smul, add_neg_cancel,
          zero_smul]
      have hu0 : star u = 0 := (star_mul_self_add_star_mul_self_eq_zero hsum).1
      exact hv (by simpa using congrArg star hu0)
    set c : ℝ := (Real.sqrt r)⁻¹
    set w : A := c • u
    have hpw : p 0 * w = w := by simp only [w, mul_smul_comm, hpu]
    have hwp : w * p i = w := by simp only [w, smul_mul_assoc, hup]
    have hww : w * star w = p 0 := by
      simp only [w, star_smul, star_trivial, smul_mul_smul_comm, hr, smul_smul]
      have hc2 : c * c * r = 1 := by
        simp only [c, ← mul_inv, Real.mul_self_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
      rw [hc2, one_smul]
    have hsw_w_mem : star w * w ∈ Subsemigroup.corner (p i) := by
      rw [Subsemigroup.mem_corner_iff (hp i).isIdempotentElem]
      refine ⟨?_, ?_⟩
      · calc p i * (star w * w) = (p i * star w) * w := (mul_assoc _ _ _).symm
          _ = star w * w := by
            have h1 : p i * star w = star w := by
              calc p i * star w = star (p i) * star w := by rw [(hp i).isSelfAdjoint.star_eq]
                _ = star (w * p i) := (star_mul _ _).symm
                _ = star w := by rw [hwp]
            rw [h1]
      · simp only [mul_assoc, hwp]
    let qC : (hp i).isIdempotentElem.Corner := ⟨star w * w, hsw_w_mem⟩
    have hqC_idem : qC * qC = qC := Subtype.ext <| by
      change (star w * w) * (star w * w) = star w * w
      calc (star w * w) * (star w * w) = star w * (w * star w) * w := by simp only [mul_assoc]
        _ = star w * p 0 * w := by rw [hww]
        _ = star w * (p 0 * w) := mul_assoc _ _ _
        _ = star w * w := by rw [hpw]
    have hw_ne : w ≠ 0 := fun h0 ↦ hp_ne 0 (by rw [← hww, h0, zero_mul])
    have hqC_ne : qC ≠ 0 := fun h0 ↦
      star_mul_self_ne_zero hw_ne (congrArg Subtype.val h0)
    have hqC_eq_one : qC = 1 := by
      obtain ⟨uC, huC⟩ := hp_div i qC hqC_ne
      calc qC = ((uC⁻¹ : _ˣ) : (hp i).isIdempotentElem.Corner) * (qC * qC) := by
            rw [← mul_assoc, ← huC, Units.inv_mul, one_mul]
        _ = ((uC⁻¹ : _ˣ) : (hp i).isIdempotentElem.Corner) * qC := by rw [hqC_idem]
        _ = 1 := by rw [← huC, Units.inv_mul]
    exact ⟨w, hpw, hwp, hww, congrArg Subtype.val hqC_eq_one⟩
  choose w hpw hwp hww hsww using hw_ex
  refine ⟨fun i j ↦ star (w i) * w j, hsww, fun i j ↦ by simp [star_mul], fun i j k l ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    calc star (w i) * w j * (star (w j) * w l)
        = star (w i) * (w j * star (w j)) * w l := by simp only [mul_assoc]
      _ = star (w i) * p 0 * w l := by rw [hww j]
      _ = star (w i) * (p 0 * w l) := mul_assoc _ _ _
      _ = star (w i) * w l := by rw [hpw l]
  · simp only [hjk, ↓reduceIte]
    have hswk : p k * star (w k) = star (w k) := by
      calc p k * star (w k) = star (p k) * star (w k) := by rw [(hp k).isSelfAdjoint.star_eq]
        _ = star (w k * p k) := (star_mul _ _).symm
        _ = star (w k) := by rw [hwp k]
    calc star (w i) * w j * (star (w k) * w l)
        = star (w i) * (w j * p j) * ((p k * star (w k)) * w l) := by rw [hwp j, hswk]
      _ = star (w i) * w j * (p j * p k) * star (w k) * w l := by simp only [mul_assoc]
      _ = 0 := by rw [hp_orth j k hjk, mul_zero, zero_mul, zero_mul]

private noncomputable def starAlgEquivMatrixOfStarMatrixUnits
    {A 𝕂 : Type*} [RealCStarAlgebra A] [Ring 𝕂] [Algebra ℝ 𝕂] [StarRing 𝕂]
    {n : ℕ} [NeZero n] {p : Fin n → A} (hp : ∀ i, IsStarProjection (p i))
    (hp_sum : ∑ i, p i = 1)
    {e : Fin n → Fin n → A}
    (he_diag : ∀ i, e i i = p i)
    (he_star : ∀ i j, star (e i j) = e j i)
    (he_mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (θ : let _ := RealCStarAlgebra.cornerRealCStarAlgebra (hp 0)
      (hp 0).isIdempotentElem.Corner ≃⋆ₐ[ℝ] 𝕂) :
    A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) 𝕂 := by
  let : RealCStarAlgebra (hp 0).isIdempotentElem.Corner :=
    RealCStarAlgebra.cornerRealCStarAlgebra (hp 0)
  have he_p0_left : ∀ i, p 0 * e 0 i = e 0 i := fun i ↦ by
    rw [← he_diag 0, he_mul 0 0 0 i]; simp
  have he_p0_right : ∀ j, e j 0 * p 0 = e j 0 := fun j ↦ by
    rw [← he_diag 0, he_mul j 0 0 0]; simp
  have hcomp_val : ∀ (i j : Fin n) (x : A),
      ((hp 0).isIdempotentElem.compress (e 0 i * x * e j 0)).val = e 0 i * x * e j 0 :=
    fun i j x ↦ by
      rw [IsIdempotentElem.val_compress]
      calc p 0 * (e 0 i * x * e j 0) * p 0
          = (p 0 * e 0 i) * x * (e j 0 * p 0) := by simp only [mul_assoc]
        _ = e 0 i * x * e j 0 := by rw [he_p0_left, he_p0_right]
  let toA : Matrix (Fin n) (Fin n) 𝕂 → A :=
    fun M ↦ ∑ i : Fin n, ∑ j : Fin n, e i 0 * (θ.symm (M i j)).val * e 0 j
  let toM : A → Matrix (Fin n) (Fin n) 𝕂 :=
    fun x ↦ Matrix.of fun i j ↦ θ ((hp 0).isIdempotentElem.compress (e 0 i * x * e j 0))
  have hleft : ∀ M, toM (toA M) = M := fun M ↦ by
    ext a b
    simp only [toM, Matrix.of_apply]
    have hmid : e 0 a * toA M * e b 0 = (θ.symm (M a b)).val := by
      simp only [toA, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · calc e 0 a * (e a 0 * (θ.symm (M a b)).val * e 0 b) * e b 0
              = (e 0 a * e a 0) * (θ.symm (M a b)).val * (e 0 b * e b 0) := by
                simp only [mul_assoc]
            _ = p 0 * (θ.symm (M a b)).val * p 0 := by
                rw [he_mul 0 a a 0, he_mul 0 b b 0]; simp [he_diag 0]
            _ = (θ.symm (M a b)).val := by
                rw [IsIdempotentElem.mul_corner_val, IsIdempotentElem.corner_val_mul]
        · intro j _ hjb
          calc e 0 a * (e a 0 * (θ.symm (M a j)).val * e 0 j) * e b 0
              = e 0 a * e a 0 * (θ.symm (M a j)).val * (e 0 j * e b 0) := by
                simp only [mul_assoc]
            _ = 0 := by rw [he_mul 0 j b 0, ite_eq_right_iff.mpr fun h ↦ absurd h hjb, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        calc e 0 a * (e i 0 * (θ.symm (M i j)).val * e 0 j) * e b 0
            = (e 0 a * e i 0) * (θ.symm (M i j)).val * e 0 j * e b 0 := by simp only [mul_assoc]
          _ = 0 := by
              rw [he_mul 0 a i 0, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hia),
                zero_mul, zero_mul, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hmid, IsIdempotentElem.compress_val, θ.apply_symm_apply]
  have hright : ∀ x, toA (toM x) = x := fun x ↦ by
    calc toA (toM x)
        = ∑ i : Fin n, ∑ j : Fin n, e i 0 * (e 0 i * x * e j 0) * e 0 j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          change e i 0 * (θ.symm (θ ((hp 0).isIdempotentElem.compress
            (e 0 i * x * e j 0)))).val * e 0 j = _
          rw [θ.symm_apply_apply, hcomp_val]
      _ = ∑ i : Fin n, ∑ j : Fin n, (e i 0 * e 0 i) * x * (e j 0 * e 0 j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_assoc]
      _ = ∑ i : Fin n, ∑ j : Fin n, p i * x * p j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [he_mul i 0 0 i, he_mul j 0 0 j]; simp [he_diag]
      _ = (∑ i : Fin n, p i) * x * (∑ j : Fin n, p j) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = x := by rw [hp_sum, one_mul, mul_one]
  have hmul : ∀ M N, toA (M * N) = toA M * toA N := fun M N ↦ by
    simp only [toA]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let valHom : (hp 0).isIdempotentElem.Corner →+ A :=
      { toFun := Subtype.val
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hval_sum : ∀ (f : Fin n → (hp 0).isIdempotentElem.Corner),
        (∑ j : Fin n, f j).val = ∑ j : Fin n, (f j).val := fun f ↦
      map_sum valHom f Finset.univ
    calc ∑ l : Fin n, e i 0 * (θ.symm ((M * N) i l)).val * e 0 l
        = ∑ l : Fin n, ∑ j : Fin n, e i 0 * (θ.symm (M i j * N j l)).val * e 0 l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.mul_apply, map_sum, hval_sum, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ l : Fin n, e i 0 * (θ.symm (M i j * N j l)).val * e 0 l :=
          Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (e i 0 * (θ.symm (M i j)).val * e 0 j) * (e k 0 * (θ.symm (N k l)).val * e 0 l) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            calc (e i 0 * (θ.symm (M i j)).val * e 0 j) *
                  (e j 0 * (θ.symm (N j l)).val * e 0 l)
                = e i 0 * (θ.symm (M i j)).val * (e 0 j * e j 0) *
                    (θ.symm (N j l)).val * e 0 l := by simp only [mul_assoc]
              _ = e i 0 * ((θ.symm (M i j)).val * p 0) * (θ.symm (N j l)).val * e 0 l := by
                  rw [he_mul 0 j j 0]; simp [he_diag 0, mul_assoc]
              _ = e i 0 * ((θ.symm (M i j)).val * (θ.symm (N j l)).val) * e 0 l := by
                  rw [IsIdempotentElem.corner_val_mul, mul_assoc (e i 0)]
              _ = e i 0 * (θ.symm (M i j * N j l)).val * e 0 l := by
                  rw [map_mul, IsIdempotentElem.Corner.val_mul]
          · intro k _ hkj
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            calc (e i 0 * (θ.symm (M i j)).val * e 0 j) *
                  (e k 0 * (θ.symm (N k l)).val * e 0 l)
                = e i 0 * (θ.symm (M i j)).val * (e 0 j * e k 0) *
                    (θ.symm (N k l)).val * e 0 l := by simp only [mul_assoc]
              _ = 0 := by
                  rw [he_mul 0 j k 0, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hkj),
                    mul_zero, zero_mul, zero_mul]
          · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = (∑ j : Fin n, e i 0 * (θ.symm (M i j)).val * e 0 j) *
            ∑ k : Fin n, ∑ l : Fin n, e k 0 * (θ.symm (N k l)).val * e 0 l := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.mul_sum]
  have hadd : ∀ M N, toA (M + N) = toA M + toA N := fun M N ↦ by
    simp only [toA, Matrix.add_apply, map_add, IsIdempotentElem.Corner.val_add, mul_add, add_mul,
      Finset.sum_add_distrib]
  have hsmul : ∀ (r : ℝ) M, toA (r • M) = r • toA M := fun r M ↦ by
    simp only [toA, Matrix.smul_apply, map_smul, IsIdempotentElem.Corner.val_smul, mul_smul_comm,
      smul_mul_assoc, Finset.smul_sum]
  have hstar : ∀ M, toA (star M) = star (toA M) := fun M ↦ by
    simp only [toA, star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hst : (θ.symm ((star M) j i)).val = star (θ.symm (M i j)).val := by
      rw [Matrix.star_apply, map_star]
      rfl
    rw [hst]
    simp only [star_mul, he_star, mul_assoc]
  exact StarAlgEquiv.symm
    { toFun := toA
      invFun := toM
      left_inv := hleft
      right_inv := hright
      map_mul' := hmul
      map_add' := hadd
      map_smul' := hsmul
      map_star' := hstar }

/-- **Wedderburn–Artin $*$-algebra classification of simple finite-dimensional real
$C^*$-algebras**: every simple finite-dimensional unital real $C^*$-algebra is $*$-isomorphic as
an $\mathbb{R}$-$*$-algebra to `Matrix (Fin n) (Fin n) 𝕂` for some `n ≥ 1` and
`𝕂 ∈ {ℝ, ℂ, ℍ[ℝ]}`. -/
theorem RealCStarAlgebra.exists_starAlgEquiv_matrix_of_isSimpleRing
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A] [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n),
      Nonempty (A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ) ∨
      Nonempty (A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ) ∨
      Nonempty (A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  obtain ⟨n, p, hp, hp_ne, hp_orth, hp_sum, hp_div⟩ :=
    RealCStarAlgebra.exists_complete_orthogonal_division_starProjections (A := A)
  have hn : n ≠ 0 := by
    intro h0
    subst h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp_sum
    exact zero_ne_one hp_sum
  have : NeZero n := ⟨hn⟩
  obtain ⟨e, he_diag, he_star, he_mul⟩ :=
    exists_starMatrixUnits_of_isSimpleRing hp hp_ne hp_orth hp_div
  refine ⟨n, inferInstance, ?_⟩
  rcases RealCStarAlgebra.exists_starAlgEquiv_corner_real_complex_or_quaternion
      (hp 0) (hp_ne 0) (hp_div 0) with hR | hC | hH
  · obtain ⟨θ⟩ := hR
    exact Or.inl ⟨starAlgEquivMatrixOfStarMatrixUnits hp hp_sum he_diag he_star he_mul θ⟩
  · obtain ⟨θ⟩ := hC
    exact Or.inr (Or.inl ⟨starAlgEquivMatrixOfStarMatrixUnits hp hp_sum he_diag he_star he_mul θ⟩)
  · obtain ⟨θ⟩ := hH
    exact Or.inr (Or.inr ⟨starAlgEquivMatrixOfStarMatrixUnits hp hp_sum he_diag he_star he_mul θ⟩)

/-- **Isometric Wedderburn–Artin classification of simple finite-dimensional real $C^*$-algebras**:
every simple finite-dimensional unital real $C^*$-algebra is isometrically $*$-isomorphic to
`Matrix (Fin n) (Fin n) 𝕂` (equipped with the `ℓ²` operator norm) for some `n ≥ 1` and
`𝕂 ∈ {ℝ, ℂ, ℍ[ℝ]}`. -/
theorem RealCStarAlgebra.exists_isometric_starAlgEquiv_matrix_of_isSimpleRing
    {A : Type*} [RealCStarAlgebra A] [FiniteDimensional ℝ A] [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n),
      (open scoped Matrix.Norms.L2Operator in
        ∃ φ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ, Isometry φ) ∨
      (open scoped Matrix.Norms.L2Operator in
        ∃ φ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ, Isometry φ) ∨
      (open scoped Matrix.Norms.QuatL2Operator in
        ∃ φ : A ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ], Isometry φ) := by
  obtain ⟨n, hn, hclass⟩ :=
    RealCStarAlgebra.exists_starAlgEquiv_matrix_of_isSimpleRing (A := A)
  refine ⟨n, hn, ?_⟩
  rcases hclass with hR | hC | hH
  · obtain ⟨φ⟩ := hR
    left
    open scoped Matrix.Norms.L2Operator in
    exact ⟨φ, isometry_of_starAlgEquiv_of_finiteDimensional φ⟩
  · obtain ⟨φ⟩ := hC
    right; left
    open scoped Matrix.Norms.L2Operator in
    exact ⟨φ, isometry_of_starAlgEquiv_of_finiteDimensional φ⟩
  · obtain ⟨φ⟩ := hH
    right; right
    open scoped Matrix.Norms.QuatL2Operator in
    exact ⟨φ, isometry_of_starAlgEquiv_of_finiteDimensional φ⟩

end Classification

/-! ### Concrete Sanity Witnesses -/

section Witnesses

/-- Concrete sanity witness: `Matrix (Fin 2) (Fin 2) ℝ` is a simple finite-dimensional real
$C^*$-algebra of real dimension `4`. -/
theorem matrixFin2Real_simple_witness :
    (open scoped Matrix.Norms.L2Operator in
      Nonempty (RealCStarAlgebra (Matrix (Fin 2) (Fin 2) ℝ))) ∧
    FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℝ) ∧
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℝ) ∧
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  refine ⟨?_, inferInstance, inferInstance, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    exact ⟨inferInstance⟩
  · simp [Module.finrank_matrix]

/-- Concrete sanity witness: `Matrix (Fin 2) (Fin 2) ℂ` is a simple finite-dimensional real
$C^*$-algebra of real dimension `8`. -/
theorem matrixFin2Complex_simple_witness :
    (open scoped Matrix.Norms.L2Operator in
      Nonempty (RealCStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ))) ∧
    FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℂ) ∧
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℂ) ∧
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) = 8 := by
  refine ⟨?_, inferInstance, inferInstance, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    exact ⟨inferInstance⟩
  · simp [Module.finrank_matrix, Complex.finrank_real_complex]

/-- Concrete sanity witness: `Matrix (Fin 2) (Fin 2) ℍ[ℝ]` is a simple finite-dimensional real
$C^*$-algebra of real dimension `16`. -/
theorem matrixFin2Quaternion_simple_witness :
    (open scoped Matrix.Norms.QuatL2Operator in
      Nonempty (RealCStarAlgebra (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))) ∧
    FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 16 := by
  refine ⟨?_, inferInstance, inferInstance, ?_⟩
  · open scoped Matrix.Norms.QuatL2Operator in
    exact ⟨inferInstance⟩
  · have hq : Module.finrank ℝ ℍ[ℝ] = 4 := by
      simpa using Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq
    simp [Module.finrank_matrix, hq]

end Witnesses

end CStarAlgebra
