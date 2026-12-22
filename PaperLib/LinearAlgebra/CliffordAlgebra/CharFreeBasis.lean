module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Characteristic-Free Faithfulness, Parity Transport, and Basis of Clifford Algebras

Over a commutative ring `R` in which `2` is not invertible, the symmetrized Chevalley isomorphism
is unavailable. Whenever `-Q` is realized as the diagonal of a (not necessarily symmetric) bilinear
form `B : M × M → R`—which holds unconditionally for every quadratic form on a free `R`-module—
Bourbaki's change-of-form isomorphism `CliffordAlgebra.changeFormEquiv` transports
`CliffordAlgebra Q` linearly onto `ExteriorAlgebra R M` without dividing by `2`.

This module proves that `changeForm` preserves the `ℤ/2ℤ` parity grading `evenOdd Q p` over every
commutative ring, constructs the characteristic-free vector retraction `CliffordAlgebra.ιInvOfBilin`
(`CliffordAlgebra Q →ₗ[R] M`), establishes characteristic-free injectivity of `algebraMap` and
`CliffordAlgebra.ι`, proves filtration stabilization `filtration Q n = ⊤` for rank-`n` free modules,
and constructs the characteristic-free subset basis `CliffordAlgebra.charFreeBasis` of cardinality
`2 ^ n`.

## Main declarations

* `CliffordAlgebra.changeForm_mem_evenOdd`, `CliffordAlgebra.changeFormEquiv_map_evenOdd`,
  `CliffordAlgebra.changeForm_mem_evenOdd_iff`: characteristic-free `ℤ/2ℤ` parity preservation and
  transport under `changeForm` and `changeFormEquiv`.
* `CliffordAlgebra.ιInvOfBilin`: characteristic-free `R`-linear left inverse to
  `CliffordAlgebra.ι Q` vanishing on `algebraMap R (CliffordAlgebra Q)`.
* `CliffordAlgebra.algebraMap_injective_of_bilin`, `CliffordAlgebra.ι_injective_of_bilin`,
  `CliffordAlgebra.ι_eq_algebraMap_iff_of_bilin`, `CliffordAlgebra.ι_eq_algebraMap_iff_of_free`:
  characteristic-free faithfulness of scalars and generators and disjointness of `R · 1` and `ι(M)`.
* `CliffordAlgebra.filtration_eq_top_of_basis`: stabilization `filtration Q n = ⊤` for a finite free
  module of rank `n` over any commutative ring `R`.
* `CliffordAlgebra.charFreeBasis`, `CliffordAlgebra.card_charFreeBasis_index`: characteristic-free
  subset basis of `CliffordAlgebra Q` indexed by `Finset I` (cardinality `2 ^ n` for `I = Fin n`).
* `CliffordAlgebra.coe_evenEquivOfIsometry_reflection`: characteristic-free conjugation formula
  for `evenEquivOfIsometry` of an orthogonal reflection `reflectionOrthogonal Q u`.
* `QuadraticForm.IsSymplecticPolarFrame`, `QuadraticForm.HasSymplecticPolarBasis`,
  `QuadraticForm.zmod2HyperbolicForm`, `QuadraticForm.zmod2AnisotropicForm`: symplectic polar
  frames, orthogonal direct sums, and the binary `ZMod 2` hyperbolic and anisotropic forms.
* `CliffordAlgebra.etaleStar`, `CliffordAlgebra.arfDiscrOp`: étale star and discriminant
  operations (`etaleStar_assoc`, `etaleStar_sq_sub_self`, `one_sub_four_mul_arfDiscrOp`).
* `CliffordAlgebra.symplecticOrderedBasis`: ordered subset basis of `CliffordAlgebra Q` attached
  to a symplectic polar basis `b`.
-/

public section

namespace CliffordAlgebra

/-! ### 1. Characteristic-free parity transport, faithfulness, and subset basis -/

section CharFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q Q' : QuadraticForm R M} {B : LinearMap.BilinForm R M}

/-- Bourbaki's `changeForm` preserves both `ℤ/2ℤ`-graded pieces `evenOdd Q p` over any commutative
ring `R`, without requiring `2` to be invertible. -/
theorem changeForm_mem_evenOdd (h : B.toQuadraticMap = Q' - Q) {p : ZMod 2}
    {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q p) :
    changeForm h x ∈ evenOdd Q' p := by
  have hshift : ∀ c : ZMod 2, (1 : ZMod 2) + (c + 1) = c := by decide
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) p with rfl | rfl
    · obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [changeForm_algebraMap]
      exact SetLike.algebraMap_mem_graded _ _
    · obtain ⟨a, rfl⟩ := exists_ι_of_mem_range_ι_pow_one hv
      rw [changeForm_ι]
      exact ι_mem_evenOdd_one Q' a
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have h₁ : changeForm h (ι Q m₂ * x) ∈ evenOdd Q' (p + 1) := by
      rw [changeForm_ι_mul]
      refine Submodule.sub_mem _ ?_ (contractLeft_mem_evenOdd (B m₂) ih)
      rw [add_comm]
      exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q' m₂) ih
    rw [mul_assoc, changeForm_ι_mul]
    refine Submodule.sub_mem _ ?_ ?_
    · simpa only [hshift] using SetLike.mul_mem_graded (ι_mem_evenOdd_one Q' m₁) h₁
    · simpa only [add_assoc, (by decide : (1 + 1 : ZMod 2) = 0), add_zero] using
        contractLeft_mem_evenOdd (B m₁) h₁

/-- `changeFormEquiv` maps `evenOdd Q p` onto `evenOdd Q' p` over any commutative ring. -/
@[simp]
theorem changeFormEquiv_map_evenOdd (h : B.toQuadraticMap = Q' - Q) (p : ZMod 2) :
    (evenOdd Q p).map (changeFormEquiv h).toLinearMap = evenOdd Q' p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact changeForm_mem_evenOdd h hy
  · intro y hy
    refine ⟨(changeFormEquiv h).symm y, ?_, (changeFormEquiv h).apply_symm_apply y⟩
    rw [changeFormEquiv_symm]
    exact changeForm_mem_evenOdd (changeForm.neg_proof h) hy

/-- Membership in `evenOdd` is invariant under `changeForm` in every characteristic. -/
@[simp, grind =]
theorem changeForm_mem_evenOdd_iff (h : B.toQuadraticMap = Q' - Q) (p : ZMod 2)
    (x : CliffordAlgebra Q) :
    changeForm h x ∈ evenOdd Q' p ↔ x ∈ evenOdd Q p := by
  change (changeFormEquiv h) x ∈ evenOdd Q' p ↔ x ∈ evenOdd Q p
  rw [← changeFormEquiv_map_evenOdd h p, Submodule.mem_map_equiv,
    (changeFormEquiv h).symm_apply_apply]

/-- Characteristic-free `R`-linear left inverse to `CliffordAlgebra.ι Q` built from a bilinear form
`B` realizing `-Q` as its associated quadratic form. -/
@[expose] def ιInvOfBilin (hB : B.toQuadraticMap = 0 - Q) : CliffordAlgebra Q →ₗ[R] M :=
  ExteriorAlgebra.ιInv ∘ₗ changeForm hB

/-- Defining formula for `CliffordAlgebra.ιInvOfBilin`. -/
theorem ιInvOfBilin_def (hB : B.toQuadraticMap = 0 - Q) :
    ιInvOfBilin hB = ExteriorAlgebra.ιInv ∘ₗ changeForm hB := rfl

/-- Evaluation of `ιInvOfBilin hB` on a Clifford generator `ι Q m` recovers `m`. -/
@[simp, grind =]
theorem ιInvOfBilin_ι (hB : B.toQuadraticMap = 0 - Q) (m : M) :
    ιInvOfBilin hB (ι Q m) = m := by
  simpa [ιInvOfBilin_def] using ExteriorAlgebra.ι_leftInverse m

/-- `ιInvOfBilin hB` vanishes on scalar elements `algebraMap R (CliffordAlgebra Q) r`. -/
@[simp, grind =]
theorem ιInvOfBilin_algebraMap (hB : B.toQuadraticMap = 0 - Q) (r : R) :
    ιInvOfBilin hB (algebraMap R (CliffordAlgebra Q) r) = 0 := by
  have hmap : ExteriorAlgebra.ιInv ∘ₗ (ExteriorAlgebra.map (0 : M →ₗ[R] M)).toLinearMap = 0 := by
    rw [ExteriorAlgebra.ιInv_comp_map, LinearMap.zero_comp]
  simpa [ιInvOfBilin_def] using LinearMap.congr_fun hmap (algebraMap R (ExteriorAlgebra R M) r)

/-- `ιInvOfBilin hB` vanishes on `1`. -/
@[simp]
theorem ιInvOfBilin_one (hB : B.toQuadraticMap = 0 - Q) :
    ιInvOfBilin hB 1 = 0 := by
  simpa using ιInvOfBilin_algebraMap hB 1

/-- Whenever `-Q` is realized by a bilinear form `B`, the scalar map `R → CliffordAlgebra Q` is
injective without any invertibility hypothesis on `2`. -/
theorem algebraMap_injective_of_bilin (hB : B.toQuadraticMap = 0 - Q) :
    Function.Injective (algebraMap R (CliffordAlgebra Q)) := by
  intro r s hrs
  have h := congrArg (changeForm hB) hrs
  rwa [changeForm_algebraMap, changeForm_algebraMap, ExteriorAlgebra.algebraMap_inj M] at h

/-- Whenever `-Q` is realized by a bilinear form `B`, the generator map
`ι Q : M → CliffordAlgebra Q` is injective in every characteristic. -/
theorem ι_injective_of_bilin (hB : B.toQuadraticMap = 0 - Q) :
    Function.Injective (ι Q) :=
  Function.LeftInverse.injective (ιInvOfBilin_ι hB)

/-- Whenever `-Q` is realized by a bilinear form `B`, a vector `ι Q m` equals a scalar `r • 1` if
and only if `m = 0` and `r = 0`. -/
theorem ι_eq_algebraMap_iff_of_bilin (hB : B.toQuadraticMap = 0 - Q) (m : M) (r : R) :
    ι Q m = algebraMap R (CliffordAlgebra Q) r ↔ m = 0 ∧ r = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hm : m = 0 := by simpa using congrArg (ιInvOfBilin hB) h
  subst hm
  rw [map_zero] at h
  exact ⟨rfl, algebraMap_injective_of_bilin hB ((map_zero _).trans h).symm⟩

/-- On a free `R`-module `M`, `ι Q m = algebraMap R (CliffordAlgebra Q) r` holds if and only if
`m = 0` and `r = 0`, over every commutative ring `R`. -/
@[simp]
theorem ι_eq_algebraMap_iff_of_free [Module.Free R M] (m : M) (r : R) :
    ι Q m = algebraMap R (CliffordAlgebra Q) r ↔ m = 0 ∧ r = 0 := by
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (-Q)
  exact ι_eq_algebraMap_iff_of_bilin (hB.trans (zero_sub Q).symm) m r

/-- For a finite free `R`-module `M` with basis `b : Basis (Fin n) R M`, the Clifford word
filtration stabilizes at `filtration Q n = ⊤` over every commutative ring `R`. -/
theorem filtration_eq_top_of_basis (Q : QuadraticForm R M) {n : ℕ}
    (b : Module.Basis (Fin n) R M) : filtration Q n = ⊤ := by
  have h0 : filtration (0 : QuadraticForm R M) n = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    rw [← b.ExteriorAlgebra.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    rw [b.exteriorAlgebra_eq_prod_map_sort]
    exact prod_map_ι_mem_filtration (0 : QuadraticForm R M) (by simpa using s.card_le_univ)
  have hB : ((-Q).toBilin b).toQuadraticMap = (0 : QuadraticForm R M) - Q := by
    rw [QuadraticMap.toQuadraticMap_toBilin, zero_sub]
  rw [eq_top_iff]
  rintro x -
  rw [← changeForm_mem_filtration_iff Q hB n x, h0]
  trivial

/-- Characteristic-free subset basis of `CliffordAlgebra Q` obtained by transporting the ordered
exterior subset basis `b.ExteriorAlgebra` along `(changeFormEquiv hB).symm`. -/
@[expose] noncomputable def charFreeBasis (Q : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q) :
    Module.Basis (Finset I) R (CliffordAlgebra Q) :=
  b.ExteriorAlgebra.map (changeFormEquiv hB).symm

/-- Defining formula for `CliffordAlgebra.charFreeBasis`. -/
theorem charFreeBasis_def (Q : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q) :
    charFreeBasis Q b hB = b.ExteriorAlgebra.map (changeFormEquiv hB).symm := rfl

/-- Evaluation of `charFreeBasis Q b hB` at a subset `s : Finset I`. -/
theorem charFreeBasis_apply (Q : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q) (s : Finset I) :
    charFreeBasis Q b hB s = (changeFormEquiv hB).symm (b.ExteriorAlgebra s) := rfl

/-- Transporting `charFreeBasis Q b hB s` back via `changeForm hB` recovers
`b.ExteriorAlgebra s`. -/
@[simp]
theorem changeForm_charFreeBasis (Q : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q) (s : Finset I) :
    changeForm hB (charFreeBasis Q b hB s) = b.ExteriorAlgebra s :=
  (changeFormEquiv hB).apply_symm_apply (b.ExteriorAlgebra s)

/-- The empty-subset basis element `charFreeBasis Q b hB ∅` equals `1`. -/
@[simp high]
theorem charFreeBasis_empty (Q : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q) :
    charFreeBasis Q b hB ∅ = 1 := by
  simp [charFreeBasis_apply, b.exteriorAlgebra_eq_prod_map_sort, changeFormEquiv_symm]

/-- The singleton-subset basis element `charFreeBasis Q b hB {i}` equals `ι Q (b i)`. -/
@[simp high]
theorem charFreeBasis_singleton (Q : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q) (i : I) :
    charFreeBasis Q b hB {i} = ι Q (b i) := by
  simp [charFreeBasis_apply, b.exteriorAlgebra_eq_prod_map_sort, changeFormEquiv_symm]

/-- If `B` vanishes strictly above the diagonal on the ordered basis `b`, then every subset basis
element `charFreeBasis Q b hB s` coincides with the ordered Clifford product of `s.sort`. -/
theorem charFreeBasis_eq_prod_map_sort_of_lt_zero (Q : QuadraticForm R M) {I : Type*}
    [LinearOrder I] (b : Module.Basis I R M) (hB : B.toQuadraticMap = 0 - Q)
    (hlt : ∀ {i j : I}, i < j → B (b i) (b j) = 0) (s : Finset I) :
    charFreeBasis Q b hB s = ((s.sort.map b).map (ι Q)).prod := by
  have hsorted : ∀ l : List I, l.Pairwise (· < ·) →
      changeForm hB ((l.map b |>.map (ι Q)).prod) =
        (l.map b |>.map (ExteriorAlgebra.ι R)).prod := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons u t ih =>
      rw [List.pairwise_cons] at hl
      simp only [List.map_cons, List.prod_cons]
      rw [changeForm_ι_mul, ih hl.2,
        contractLeft_prod_map_ι_eq_zero _ fun w hw ↦ by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact hlt (hl.1 v hv), sub_zero]
  apply (changeFormEquiv hB).injective
  change changeForm hB _ = changeForm hB _
  rw [changeForm_charFreeBasis, b.exteriorAlgebra_eq_prod_map_sort]
  exact (hsorted s.sort s.sortedLT_sort.pairwise).symm

/-- For a basis indexed by `Fin n`, the index set `Finset (Fin n)` of `charFreeBasis` has
cardinality `2 ^ n`. -/
theorem card_charFreeBasis_index (n : ℕ) : Fintype.card (Finset (Fin n)) = 2 ^ n := by
  simp

/-- Non-vacuity witness: over `ZMod 2` (where `2` is not invertible), the scalar map and generator
map into `CliffordAlgebra Q` on `Fin 2 → ZMod 2` are both injective. -/
theorem injective_algebraMap_and_ι_zmod2 (Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2)) :
    Function.Injective (algebraMap (ZMod 2) (CliffordAlgebra Q)) ∧
      Function.Injective (ι Q) :=
  ⟨algebraMap_injective_of_free Q, ι_injective_of_free Q⟩

end CharFree

/-! ### 2. Orthogonal reflections on `even Q` -/

section ReflectionEven

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

private noncomputable def unitIota (Q : QuadraticForm R M) (u : M) [Invertible (Q u)] :
    (CliffordAlgebra Q)ˣ where
  val := ι Q u
  inv := ⅟(Q u) • ι Q u
  val_inv := by
    rw [mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul, invOf_mul_self,
      one_smul]
  inv_val := by
    rw [smul_mul_assoc, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul, invOf_mul_self,
      one_smul]

private theorem neg_unitIota_conj_ι (u v : M) [Invertible (Q u)] :
    -((unitIota Q u : CliffordAlgebra Q) * ι Q v * ↑(unitIota Q u)⁻¹) =
      ι Q (TauCeti.QuadraticMap.reflection Q u v) := by
  have huv : (unitIota Q u : CliffordAlgebra Q) * ι Q v =
      QuadraticMap.polar Q u v • (1 : CliffordAlgebra Q) - ι Q v * unitIota Q u := by
    change ι Q u * ι Q v = _; rw [← Algebra.algebraMap_eq_smul_one]; exact ι_mul_ι_comm u v
  rw [huv, sub_mul, mul_assoc, Units.mul_inv, mul_one, smul_one_mul,
    TauCeti.QuadraticMap.reflection_apply, map_sub, map_smul]
  change -(QuadraticMap.polar Q u v • (⅟(Q u) • ι Q u) - ι Q v) = _
  rw [smul_smul, mul_comm (QuadraticMap.polar Q u v)]; abel

/-- Unconditionally over any commutative ring `R`, for any `u : M` with `[Invertible (Q u)]`, the
even Clifford automorphism induced by `reflectionOrthogonal Q u` acts by conjugation by `ι Q u`. -/
theorem coe_evenEquivOfIsometry_reflection (u : M) [Invertible (Q u)] (x : even Q) :
    (evenEquivOfIsometry
      (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
        (TauCeti.QuadraticMap.reflectionOrthogonal Q u)) x : CliffordAlgebra Q) =
      ι Q u * (x : CliffordAlgebra Q) * (⅟(Q u) • ι Q u) := by
  let e := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
    (TauCeti.QuadraticMap.reflectionOrthogonal Q u)
  let φ : even Q →ₐ[R] CliffordAlgebra Q := (even Q).val.comp (evenEquivOfIsometry e).toAlgHom
  let ψ : even Q →ₐ[R] CliffordAlgebra Q :=
    { toFun y := (unitIota Q u : CliffordAlgebra Q) * (y : CliffordAlgebra Q) * ↑(unitIota Q u)⁻¹
      map_one' := by simp
      map_mul' y₁ y₂ := by
        simp only [Subalgebra.coe_mul, mul_assoc]
        rw [← mul_assoc (↑(unitIota Q u)⁻¹ : CliffordAlgebra Q), Units.inv_mul, one_mul]
      map_zero' := by simp
      map_add' y₁ y₂ := by simp [mul_add, add_mul]
      commutes' r := by
        rw [Subalgebra.coe_algebraMap, ← Algebra.commutes r (unitIota Q u : CliffordAlgebra Q),
          mul_assoc, Units.mul_inv, mul_one] }
  have hφψ : φ = ψ := even.algHom_ext Q <| EvenHom.ext <| LinearMap.ext₂ fun m₁ m₂ ↦ by
    change (evenEquivOfIsometry e ((even.ι Q).bilin m₁ m₂) : CliffordAlgebra Q) =
      (unitIota Q u : CliffordAlgebra Q) * (ι Q m₁ * ι Q m₂) * ↑(unitIota Q u)⁻¹
    rw [evenEquivOfIsometry_ι, coe_even_ι_bilin]
    have hm1 : e m₁ = TauCeti.QuadraticMap.reflection Q u m₁ := by simp [e]
    have hm2 : e m₂ = TauCeti.QuadraticMap.reflection Q u m₂ := by simp [e]
    rw [hm1, hm2, ← neg_unitIota_conj_ι u m₁, ← neg_unitIota_conj_ι u m₂, neg_mul_neg]
    simp only [mul_assoc]
    rw [← mul_assoc (↑(unitIota Q u)⁻¹ : CliffordAlgebra Q), Units.inv_mul, one_mul]
  exact AlgHom.congr_fun hφψ x

end ReflectionEven

end CliffordAlgebra

/-! ### 3. Symplectic polar frames and direct sums -/

namespace QuadraticForm

section SymplecticPolarFrame

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A *symplectic polar frame* of half-rank `m` for `Q : QuadraticForm R M` is a pair of `m`-tuples
`e, f : Fin m → M` whose polar pairings satisfy `B_Q(e_i, f_j) = δ_{i j}` and
`B_Q(e_i, e_j) = B_Q(f_i, f_j) = 0` for `i ≠ j`. -/
@[expose] def IsSymplecticPolarFrame (Q : QuadraticForm R M) {m : ℕ} (e f : Fin m → M) : Prop :=
  (∀ i j, QuadraticMap.polar Q (e i) (f j) = if i = j then 1 else 0) ∧
    (∀ i j, i ≠ j → QuadraticMap.polar Q (e i) (e j) = 0) ∧
    (∀ i j, i ≠ j → QuadraticMap.polar Q (f i) (f j) = 0)

/-- Defining equation for `QuadraticForm.IsSymplecticPolarFrame`. -/
theorem isSymplecticPolarFrame_def (Q : QuadraticForm R M) {m : ℕ} (e f : Fin m → M) :
    Q.IsSymplecticPolarFrame e f =
      ((∀ i j, QuadraticMap.polar Q (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.polar Q (e i) (e j) = 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.polar Q (f i) (f j) = 0)) := rfl

/-- Characterization of `QuadraticForm.IsSymplecticPolarFrame e f` in terms of polar pairings. -/
@[grind =]
theorem isSymplecticPolarFrame_iff {Q : QuadraticForm R M} {m : ℕ} {e f : Fin m → M} :
    Q.IsSymplecticPolarFrame e f ↔
      (∀ i j, QuadraticMap.polar Q (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.polar Q (e i) (e j) = 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.polar Q (f i) (f j) = 0) := Iff.rfl

/-- Transport of a symplectic polar frame along a quadratic isometry. -/
theorem IsSymplecticPolarFrame.map {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} {m : ℕ} {e f : Fin m → M}
    (h : Q.IsSymplecticPolarFrame e f) (φ : Q →qᵢ Q') :
    Q'.IsSymplecticPolarFrame (φ ∘ e) (φ ∘ f) :=
  ⟨fun i j ↦ (φ.polar_apply (e i) (f j)).trans (h.1 i j),
    fun i j hij ↦ (φ.polar_apply (e i) (e j)).trans (h.2.1 i j hij),
    fun i j hij ↦ (φ.polar_apply (f i) (f j)).trans (h.2.2 i j hij)⟩

/-- Orthogonal direct sum of two symplectic polar frames on `Q₁.prod Q₂`. -/
theorem IsSymplecticPolarFrame.prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {m₁ m₂ : ℕ} {e₁ f₁ : Fin m₁ → M₁} {e₂ f₂ : Fin m₂ → M₂}
    (h₁ : Q₁.IsSymplecticPolarFrame e₁ f₁) (h₂ : Q₂.IsSymplecticPolarFrame e₂ f₂) :
    QuadraticForm.IsSymplecticPolarFrame (Q₁.prod Q₂)
      (Fin.append (fun i ↦ (e₁ i, 0)) (fun j ↦ (0, e₂ j)))
      (Fin.append (fun i ↦ (f₁ i, 0)) (fun j ↦ (0, f₂ j))) := by
  have hne : ∀ (a : Fin m₁) (b : Fin m₂), Fin.castAdd m₂ a ≠ Fin.natAdd m₁ b := fun a b h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  have hdiag : ∀ {u₁ : Fin m₁ → M₁} {u₂ : Fin m₂ → M₂},
      (∀ i j, i ≠ j → QuadraticMap.polar Q₁ (u₁ i) (u₁ j) = 0) →
      (∀ i j, i ≠ j → QuadraticMap.polar Q₂ (u₂ i) (u₂ j) = 0) →
      ∀ i j, i ≠ j → QuadraticMap.polar (Q₁.prod Q₂)
        (Fin.append (fun i ↦ (u₁ i, 0)) (fun j ↦ (0, u₂ j)) i)
        (Fin.append (fun i ↦ (u₁ i, 0)) (fun j ↦ (0, u₂ j)) j) = 0 := by
    intro u₁ u₂ hu₁ hu₂ i
    refine Fin.addCases (fun i₁ j hij ↦ ?_) (fun i₂ j hij ↦ ?_) i
    · revert hij; refine Fin.addCases (fun j₁ hij ↦ ?_) (fun _ _ ↦ ?_) j
      · simpa [Fin.append_left, QuadraticMap.polar_prod] using
          hu₁ i₁ j₁ fun h ↦ hij (congrArg (Fin.castAdd m₂) h)
      · simp [Fin.append_left, Fin.append_right, QuadraticMap.polar_prod]
    · revert hij; refine Fin.addCases (fun _ _ ↦ ?_) (fun j₂ hij ↦ ?_) j
      · simp [Fin.append_left, Fin.append_right, QuadraticMap.polar_prod]
      · simpa [Fin.append_right, QuadraticMap.polar_prod] using
          hu₂ i₂ j₂ fun h ↦ hij (congrArg (Fin.natAdd m₁) h)
  refine ⟨fun i j ↦ ?_, hdiag h₁.2.1 h₂.2.1, hdiag h₁.2.2 h₂.2.2⟩
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · simpa [Fin.append_left, QuadraticMap.polar_prod] using h₁.1 i₁ j₁
  · simp [Fin.append_left, Fin.append_right, QuadraticMap.polar_prod, hne i₁ j₂]
  · simp [Fin.append_left, Fin.append_right, QuadraticMap.polar_prod, (hne j₁ i₂).symm]
  · simpa [Fin.append_right, QuadraticMap.polar_prod] using h₂.1 i₂ j₂

/-- Predicate asserting that `Q : QuadraticForm R M` admits a finite symplectic polar basis. -/
@[expose] def HasSymplecticPolarBasis (Q : QuadraticForm R M) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) R M),
    Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))

/-- Defining equation for `QuadraticForm.HasSymplecticPolarBasis`. -/
theorem hasSymplecticPolarBasis_def (Q : QuadraticForm R M) :
    Q.HasSymplecticPolarBasis =
      ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) R M),
        Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := rfl

/-- Characterization of `QuadraticForm.HasSymplecticPolarBasis`. -/
@[grind =]
theorem hasSymplecticPolarBasis_iff {Q : QuadraticForm R M} :
    Q.HasSymplecticPolarBasis ↔
      ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) R M),
        Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := Iff.rfl

/-- Direct-sum symplectic basis on `M × N` built from symplectic bases of `M` and `N`. -/
noncomputable def prodSymplecticBasis {N : Type*} [AddCommGroup N] [Module R N]
    {m₁ m₂ : ℕ} (b₁ : Module.Basis (Fin m₁ ⊕ Fin m₁) R M)
    (b₂ : Module.Basis (Fin m₂ ⊕ Fin m₂) R N) :
    Module.Basis (Fin (m₁ + m₂) ⊕ Fin (m₁ + m₂)) R (M × N) :=
  (b₁.prod b₂).reindex <|
    (Equiv.sumAssoc _ _ _).trans <|
      (Equiv.sumCongr (Equiv.refl _) <|
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))).trans
          (Equiv.sumAssoc _ _ _)).trans <|
        (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- Left-summand coordinate vectors of `prodSymplecticBasis b₁ b₂`. -/
theorem prodSymplecticBasis_inl {N : Type*} [AddCommGroup N] [Module R N]
    {m₁ m₂ : ℕ} (b₁ : Module.Basis (Fin m₁ ⊕ Fin m₁) R M)
    (b₂ : Module.Basis (Fin m₂ ⊕ Fin m₂) R N) :
    (fun i ↦ prodSymplecticBasis b₁ b₂ (.inl i)) =
      Fin.append (fun i ↦ (b₁ (.inl i), 0)) (fun j ↦ (0, b₂ (.inl j))) := by
  ext i <;> refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [prodSymplecticBasis, Fin.append_left, Fin.append_right]

/-- Right-summand coordinate vectors of `prodSymplecticBasis b₁ b₂`. -/
theorem prodSymplecticBasis_inr {N : Type*} [AddCommGroup N] [Module R N]
    {m₁ m₂ : ℕ} (b₁ : Module.Basis (Fin m₁ ⊕ Fin m₁) R M)
    (b₂ : Module.Basis (Fin m₂ ⊕ Fin m₂) R N) :
    (fun i ↦ prodSymplecticBasis b₁ b₂ (.inr i)) =
      Fin.append (fun i ↦ (b₁ (.inr i), 0)) (fun j ↦ (0, b₂ (.inr j))) := by
  ext i <;> refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [prodSymplecticBasis, Fin.append_left, Fin.append_right]

/-- Orthogonal direct sum of spaces with symplectic polar bases admits a symplectic polar basis. -/
theorem HasSymplecticPolarBasis.prod {N : Type*} [AddCommGroup N] [Module R N]
    {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N}
    (h₁ : Q₁.HasSymplecticPolarBasis) (h₂ : Q₂.HasSymplecticPolarBasis) :
    HasSymplecticPolarBasis (Q₁.prod Q₂) := by
  obtain ⟨m₁, b₁, hb₁⟩ := h₁; obtain ⟨m₂, b₂, hb₂⟩ := h₂
  refine ⟨m₁ + m₂, prodSymplecticBasis b₁ b₂, ?_⟩
  rw [prodSymplecticBasis_inl, prodSymplecticBasis_inr]; exact hb₁.prod hb₂

/-- Non-vacuity witness: on `Fin 2 → ℚ`, the zero quadratic form does not admit a positive-rank
symplectic polar frame (`polar 0 = 0 ≠ 1`). -/
theorem not_isSymplecticPolarFrame_zero_rat (e f : Fin 1 → (Fin 2 → ℚ)) :
    ¬ (0 : QuadraticForm ℚ (Fin 2 → ℚ)).IsSymplecticPolarFrame e f := fun h ↦ by
  have h0 := h.1 0 0; simp [QuadraticMap.polar] at h0

/-- The binary hyperbolic plane `Q_0(x) = x 0 * x 1` on `Fin 2 → ZMod 2`. -/
@[expose] def zmod2HyperbolicForm : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2)

/-- Defining formula for `QuadraticForm.zmod2HyperbolicForm`. -/
theorem zmod2HyperbolicForm_def :
    zmod2HyperbolicForm =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2) := rfl

/-- Evaluation formula `zmod2HyperbolicForm x = x 0 * x 1`. -/
@[simp, grind =]
theorem zmod2HyperbolicForm_apply (x : Fin 2 → ZMod 2) : zmod2HyperbolicForm x = x 0 * x 1 := rfl

/-- The binary anisotropic norm form `Q_1(x) = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2` on
`Fin 2 → ZMod 2`. -/
@[expose] def zmod2AnisotropicForm : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.sq.comp (LinearMap.proj (R := ZMod 2) (0 : Fin 2)) +
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2) +
    QuadraticMap.sq.comp (LinearMap.proj (R := ZMod 2) (1 : Fin 2))

/-- Defining formula for `QuadraticForm.zmod2AnisotropicForm`. -/
theorem zmod2AnisotropicForm_def :
    zmod2AnisotropicForm =
      QuadraticMap.sq.comp (LinearMap.proj (R := ZMod 2) (0 : Fin 2)) +
        QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2) +
        QuadraticMap.sq.comp (LinearMap.proj (R := ZMod 2) (1 : Fin 2)) := rfl

/-- Evaluation formula `zmod2AnisotropicForm x = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2`. -/
@[simp, grind =]
theorem zmod2AnisotropicForm_apply (x : Fin 2 → ZMod 2) :
    zmod2AnisotropicForm x = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
  change x 0 * x 0 + x 0 * x 1 + x 1 * x 1 = _
  rw [sq, sq]

/-- `zmod2AnisotropicForm` and `zmod2HyperbolicForm` have identical polar bilinear forms. -/
theorem polarBilin_zmod2AnisotropicForm_eq :
    zmod2AnisotropicForm.polarBilin = zmod2HyperbolicForm.polarBilin := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, QuadraticMap.polar]
  simp only [Pi.add_apply, zmod2AnisotropicForm_apply, zmod2HyperbolicForm_apply]
  have hadd_sq : ∀ u v : ZMod 2, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by decide
  rw [hadd_sq, hadd_sq]; ring

/-- Standard symplectic polar basis of `Fin 2 → ZMod 2` indexed by `Fin 1 ⊕ Fin 1`. -/
noncomputable def zmod2Fin2Basis : Module.Basis (Fin 1 ⊕ Fin 1) (ZMod 2) (Fin 2 → ZMod 2) :=
  (Pi.basisFun (ZMod 2) (Fin 2)).reindex
    { toFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }

/-- First basis vector `zmod2Fin2Basis (.inl 0) = ![1, 0]`. -/
@[simp]
theorem zmod2Fin2Basis_inl_zero : zmod2Fin2Basis (.inl 0) = ![1, 0] := by
  ext k; fin_cases k <;> simp [zmod2Fin2Basis]

/-- Second basis vector `zmod2Fin2Basis (.inr 0) = ![0, 1]`. -/
@[simp]
theorem zmod2Fin2Basis_inr_zero : zmod2Fin2Basis (.inr 0) = ![0, 1] := by
  ext k; fin_cases k <;> simp [zmod2Fin2Basis]

/-- `zmod2Fin2Basis` forms a symplectic polar frame for `zmod2HyperbolicForm`. -/
theorem isSymplecticPolarFrame_zmod2HyperbolicForm :
    zmod2HyperbolicForm.IsSymplecticPolarFrame
      (fun i ↦ zmod2Fin2Basis (.inl i)) (fun i ↦ zmod2Fin2Basis (.inr i)) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij⟩
  fin_cases i; fin_cases j
  change QuadraticMap.polar zmod2HyperbolicForm (zmod2Fin2Basis (.inl 0))
    (zmod2Fin2Basis (.inr 0)) = if (0 : Fin 1) = 0 then 1 else 0
  rw [ite_eq_left rfl, zmod2Fin2Basis_inl_zero, zmod2Fin2Basis_inr_zero, QuadraticMap.polar]
  decide

/-- `zmod2Fin2Basis` forms a symplectic polar frame for `zmod2AnisotropicForm`. -/
theorem isSymplecticPolarFrame_zmod2AnisotropicForm :
    zmod2AnisotropicForm.IsSymplecticPolarFrame
      (fun i ↦ zmod2Fin2Basis (.inl i)) (fun i ↦ zmod2Fin2Basis (.inr i)) := by
  have hb := isSymplecticPolarFrame_zmod2HyperbolicForm
  have hpol : ∀ x y, QuadraticMap.polar zmod2AnisotropicForm x y =
      QuadraticMap.polar zmod2HyperbolicForm x y := fun x y ↦ by
    simpa only [QuadraticMap.polarBilin_apply_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun polarBilin_zmod2AnisotropicForm_eq x) y
  simp_rw [isSymplecticPolarFrame_iff, hpol] at hb ⊢; exact hb

/-- `zmod2HyperbolicForm` admits a symplectic polar basis. -/
theorem hasSymplecticPolarBasis_zmod2HyperbolicForm :
    zmod2HyperbolicForm.HasSymplecticPolarBasis :=
  ⟨1, zmod2Fin2Basis, isSymplecticPolarFrame_zmod2HyperbolicForm⟩

/-- `zmod2AnisotropicForm` admits a symplectic polar basis. -/
theorem hasSymplecticPolarBasis_zmod2AnisotropicForm :
    zmod2AnisotropicForm.HasSymplecticPolarBasis :=
  ⟨1, zmod2Fin2Basis, isSymplecticPolarFrame_zmod2AnisotropicForm⟩

end SymplecticPolarFrame

end QuadraticForm

/-! ### 4. Étale star composition and discriminant operation -/

namespace CliffordAlgebra

section EtaleStar

variable {A : Type*} [Ring A]

/-- The étale star binary operation `x ⋆ y = x + y - 2 * (x * y)` on an associative unital ring. -/
@[expose] def etaleStar (x y : A) : A := x + y - 2 * (x * y)

/-- Defining formula for `etaleStar`. -/
theorem etaleStar_def (x y : A) : etaleStar x y = x + y - 2 * (x * y) := rfl

/-- Left identity `0 ⋆ x = x` for the étale star composition. -/
@[simp, grind =] theorem etaleStar_zero_left (x : A) : etaleStar 0 x = x := by simp [etaleStar]

/-- Right identity `x ⋆ 0 = x` for the étale star composition. -/
@[simp, grind =] theorem etaleStar_zero_right (x : A) : etaleStar x 0 = x := by simp [etaleStar]

/-- Associativity `(x ⋆ y) ⋆ z = x ⋆ (y ⋆ z)` of the étale star composition. -/
theorem etaleStar_assoc (x y z : A) :
    etaleStar (etaleStar x y) z = etaleStar x (etaleStar y z) := by
  simp only [etaleStar]; noncomm_ring

/-- Commuting ring elements commute under `etaleStar`. -/
theorem etaleStar_comm_of_commute {x y : A} (h : Commute x y) : etaleStar x y = etaleStar y x := by
  rw [etaleStar, etaleStar, add_comm x y, h.eq]

/-- Multiplicative polarization identity `1 - 2 * (x ⋆ y) = (1 - 2 * x) * (1 - 2 * y)`. -/
theorem one_sub_two_mul_etaleStar (x y : A) :
    1 - 2 * etaleStar x y = (1 - 2 * x) * (1 - 2 * y) := by
  simp only [etaleStar]; noncomm_ring

/-- Left complement law `(1 - x) ⋆ y = 1 - (x ⋆ y)`. -/
theorem one_sub_etaleStar (x y : A) : etaleStar (1 - x) y = 1 - etaleStar x y := by
  simp only [etaleStar]; noncomm_ring

/-- Right complement law `x ⋆ (1 - y) = 1 - (x ⋆ y)`. -/
theorem etaleStar_one_sub (x y : A) : etaleStar x (1 - y) = 1 - etaleStar x y := by
  simp only [etaleStar]; noncomm_ring

/-- Simultaneous complement invariance `(1 - x) ⋆ (1 - y) = x ⋆ y`. -/
@[simp, grind =] theorem one_sub_etaleStar_one_sub (x y : A) :
    etaleStar (1 - x) (1 - y) = etaleStar x y := by
  rw [one_sub_etaleStar, etaleStar_one_sub, sub_sub_cancel]

end EtaleStar

section ArfDiscrOp

variable {R : Type*} [CommRing R]

/-- The quadratic-discriminant scalar operation `c ⋄ d = c + d - 4 * (c * d)`. -/
@[expose] def arfDiscrOp (c d : R) : R := c + d - 4 * (c * d)

/-- Defining formula for `arfDiscrOp`. -/
theorem arfDiscrOp_def (c d : R) : arfDiscrOp c d = c + d - 4 * (c * d) := rfl

/-- Left identity `0 ⋄ d = d` for `arfDiscrOp`. -/
@[simp, grind =] theorem arfDiscrOp_zero_left (d : R) : arfDiscrOp 0 d = d := by simp [arfDiscrOp]

/-- Right identity `c ⋄ 0 = c` for `arfDiscrOp`. -/
@[simp, grind =] theorem arfDiscrOp_zero_right (c : R) : arfDiscrOp c 0 = c := by simp [arfDiscrOp]

/-- Discriminant factor identity `1 - 4 * (c ⋄ d) = (1 - 4 * c) * (1 - 4 * d)`. -/
theorem one_sub_four_mul_arfDiscrOp (c d : R) :
    1 - 4 * arfDiscrOp c d = (1 - 4 * c) * (1 - 4 * d) := by
  simp only [arfDiscrOp]; ring

/-- If commuting elements `x, y` of an `R`-algebra `A` satisfy `x ^ 2 - x + c · 1 = 0` and
`y ^ 2 - y + d · 1 = 0`, then `w = etaleStar x y` satisfies `w ^ 2 - w + (c ⋄ d) · 1 = 0`. -/
theorem etaleStar_sq_sub_self {A : Type*} [Ring A] [Algebra R A] {x y : A} {c d : R}
    (hxy : Commute x y) (hx : x ^ 2 - x + algebraMap R A c = 0)
    (hy : y ^ 2 - y + algebraMap R A d = 0) :
    etaleStar x y ^ 2 - etaleStar x y + algebraMap R A (arfDiscrOp c d) = 0 := by
  set a := algebraMap R A c; set b := algebraMap R A d
  have hx2 : x * x = x - a := by rw [← zero_add (x - a), ← hx]; noncomm_ring
  have hy2 : y * y = y - b := by rw [← zero_add (y - b), ← hy]; noncomm_ring
  have hyx : y * x = x * y := hxy.symm.eq
  have h1 : x * (x * y) = x * y - a * y := by rw [← mul_assoc, hx2, sub_mul]
  have h2 : y * (x * y) = x * y - x * b := by rw [← mul_assoc, hyx, mul_assoc, hy2, mul_sub]
  have h3 : x * (y * x) = x * y - a * y := by rw [hyx, h1]
  have h4 : x * (y * y) = x * y - x * b := by rw [hy2, mul_sub]
  have h5 : x * (y * (x * y)) = x * y - x * b - a * y + a * b := by
    rw [h2, mul_sub, h1, ← mul_assoc, hx2, sub_mul, sub_sub_eq_add_sub]; abel
  rw [show algebraMap R A (arfDiscrOp c d) = a + b - 4 * (a * b) by
    simp only [arfDiscrOp, map_sub, map_add, map_mul, map_ofNat, a, b], etaleStar]
  calc (x + y - 2 * (x * y)) ^ 2 - (x + y - 2 * (x * y)) + (a + b - 4 * (a * b))
      = x * x + y * x - 2 * (x * (y * x)) + x * y + y * y - 2 * (y * (x * y)) -
          2 * (x * (x * y)) - 2 * (x * (y * y)) + 4 * (x * (y * (x * y))) -
          (x + y - 2 * (x * y)) + (a + b - 4 * (a * b)) := by noncomm_ring
    _ = (x - a) + x * y - 2 * (x * y - a * y) + x * y + (y - b) - 2 * (x * y - x * b) -
          2 * (x * y - a * y) - 2 * (x * y - x * b) + 4 * (x * y - x * b - a * y + a * b) -
          (x + y - 2 * (x * y)) + (a + b - 4 * (a * b)) := by
        rw [h5, h3, h4, h1, h2, hx2, hy2, hyx]
    _ = 0 := by noncomm_ring

end ArfDiscrOp

end CliffordAlgebra

/-! ### 5. Ordered symplectic Clifford basis -/

namespace CliffordAlgebra

section SymplecticOrderedBasis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {m : ℕ}

/-- Lexicographic reindexing `(Fin m ⊕ Fin m) ≃ (Fin m ×ₗ Bool)` ordering `e_0, f_0, ...`. -/
@[expose] def sumEquivProdLex : (Fin m ⊕ Fin m) ≃ (Fin m ×ₗ Bool) where
  toFun | .inl i => toLex (i, false) | .inr i => toLex (i, true)
  invFun p := match ofLex p with | (i, false) => .inl i | (i, true) => .inr i
  left_inv x := by cases x <;> rfl
  right_inv p := by change toLex _ = p; rcases p with ⟨_, false | true⟩ <;> rfl

/-- Symplectic basis `b : Basis (Fin m ⊕ Fin m) R M` reindexed along `sumEquivProdLex`. -/
@[expose] noncomputable def bProd (b : Module.Basis (Fin m ⊕ Fin m) R M) :
    Module.Basis (Fin m ×ₗ Bool) R M := b.reindex sumEquivProdLex

private noncomputable def symplecticBlockBilin (Q : QuadraticForm R M)
    (b : Module.Basis (Fin m ⊕ Fin m) R M) : LinearMap.BilinForm R M :=
  b.constr (S := R) fun u ↦ b.constr (S := R) fun v ↦ match u, v with
    | .inl i, .inl j => if i = j then -Q (b (.inl i)) else 0
    | .inr i, .inr j => if i = j then -Q (b (.inr i)) else 0
    | .inr i, .inl j => if i = j then -1 else 0
    | .inl _, .inr _ => 0

private theorem symplecticBlockBilin_apply (Q : QuadraticForm R M)
    (b : Module.Basis (Fin m ⊕ Fin m) R M) (u v : Fin m ⊕ Fin m) :
    symplecticBlockBilin Q b (b u) (b v) = match u, v with
      | .inl i, .inl j => if i = j then -Q (b (.inl i)) else 0
      | .inr i, .inr j => if i = j then -Q (b (.inr i)) else 0
      | .inr i, .inl j => if i = j then -1 else 0
      | .inl _, .inr _ => 0 := by simp [symplecticBlockBilin]

private lemma map_sum_ortho_fin (Q : QuadraticForm R M) {k : ℕ} (v : Fin k → M)
    (ho : ∀ i j, i ≠ j → QuadraticMap.polar Q (v i) (v j) = 0) :
    Q (∑ i, v i) = ∑ i, Q (v i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, QuadraticMap.map_add ⇑Q, Fin.sum_univ_castSucc]
    have hp : QuadraticMap.polar Q (∑ i : Fin k, v i.castSucc) (v (Fin.last k)) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ ho i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    rw [hp, add_zero, ih (fun i ↦ v i.castSucc) fun i j hij ↦
      ho i.castSucc j.castSucc ((Fin.castSucc_injective k).ne hij)]

private theorem symplecticBlockBilin_toQuadraticMap (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    (symplecticBlockBilin Q b).toQuadraticMap = 0 - Q := by
  ext x; rw [zero_sub, LinearMap.BilinMap.toQuadraticMap_apply, neg_apply]
  let c := b.repr x
  let p : Fin m → M := fun i ↦ c (.inl i) • b (.inl i) + c (.inr i) • b (.inr i)
  have hx : x = ∑ i : Fin m, p i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hp_ortho : ∀ i j, i ≠ j → QuadraticMap.polar Q (p i) (p j) = 0 := fun i j hij ↦ by
    have hef : QuadraticMap.polar Q (b (.inl i)) (b (.inr j)) = 0 := by simpa [hij] using hb.1 i j
    have hfe : QuadraticMap.polar Q (b (.inr i)) (b (.inl j)) = 0 := by
      rw [QuadraticMap.polar_comm]; simpa [Ne.symm hij] using hb.1 j i
    simp [p, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hb.2.1 i j hij, hb.2.2 i j hij, hef, hfe]
  have hQ : Q x = ∑ i : Fin m,
      (c (.inl i) ^ 2 * Q (b (.inl i)) + c (.inr i) ^ 2 * Q (b (.inr i)) +
        c (.inl i) * c (.inr i)) := by
    rw [hx, map_sum_ortho_fin Q p hp_ortho]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hb.1 i i]; simp only [↓reduceIte, smul_eq_mul]; ring
  have hB : symplecticBlockBilin Q b x x = ∑ i : Fin m,
      (-(c (.inl i) ^ 2 * Q (b (.inl i))) - c (.inr i) ^ 2 * Q (b (.inr i)) -
        c (.inl i) * c (.inr i)) := by
    rw [hx]; simp_rw [LinearMap.map_sum₂, map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [p, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        symplecticBlockBilin_apply, ↓reduceIte, smul_eq_mul]; ring
    · intro j _ hji
      simp only [p, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        symplecticBlockBilin_apply, hji, ↓reduceIte, smul_eq_mul]; ring
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hB, hQ, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem symplecticBlockBilin_bProd_of_lt (b : Module.Basis (Fin m ⊕ Fin m) R M)
    {u v : Fin m ×ₗ Bool} (huv : u < v) :
    symplecticBlockBilin Q b (bProd b u) (bProd b v) = 0 := by
  rcases Prod.Lex.lt_iff.mp huv with hij | ⟨hij, hbool⟩
  · have hne : (ofLex u).1 ≠ (ofLex v).1 := hij.ne
    rcases h1 : ofLex u with ⟨i, false | true⟩ <;> rcases h2 : ofLex v with ⟨j, false | true⟩
    all_goals
      simp only [h1, h2] at hne
      simp [bProd, sumEquivProdLex, h1, h2, symplecticBlockBilin_apply, hne]
  · rcases h1 : ofLex u with ⟨i, c1⟩; rcases h2 : ofLex v with ⟨j, c2⟩
    simp only [h1, h2] at hij hbool; subst hij
    cases c1 <;> cases c2
    · exact absurd hbool (lt_irrefl false)
    · simp [bProd, sumEquivProdLex, h1, h2, symplecticBlockBilin_apply]
    · exact absurd hbool (by decide)
    · exact absurd hbool (lt_irrefl true)

/-- Local factor `(ι_Q(e_i))^{a_i} (ι_Q(f_i))^{b_i}` of an ordered symplectic Clifford monomial. -/
@[expose] noncomputable def symplecticPlaneFactor (Q : QuadraticForm R M)
    (b : Module.Basis (Fin m ⊕ Fin m) R M) (s : Finset (Fin m ×ₗ Bool)) (i : Fin m) :
    CliffordAlgebra Q :=
  (if toLex (i, false) ∈ s then ι Q (b (.inl i)) else 1) *
    (if toLex (i, true) ∈ s then ι Q (b (.inr i)) else 1)

/-- Defining formula for `symplecticPlaneFactor`. -/
theorem symplecticPlaneFactor_def (Q : QuadraticForm R M) (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (s : Finset (Fin m ×ₗ Bool)) (i : Fin m) :
    symplecticPlaneFactor Q b s i =
      (if toLex (i, false) ∈ s then ι Q (b (.inl i)) else 1) *
        (if toLex (i, true) ∈ s then ι Q (b (.inr i)) else 1) := rfl

/-- Ordered subset basis of `CliffordAlgebra Q` indexed by `Finset (Fin m ×ₗ Bool)` associated to a
symplectic polar basis `b`, constructed via the lower-triangular block bilinear form `B` with
`B(e_i, e_i) = -Q(e_i)`, `B(f_i, f_i) = -Q(f_i)`, `B(f_i, e_i) = -1`, and `0` elsewhere. -/
noncomputable def symplecticOrderedBasis (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Module.Basis (Finset (Fin m ×ₗ Bool)) R (CliffordAlgebra Q) :=
  charFreeBasis Q (bProd b) (symplecticBlockBilin_toQuadraticMap b hb)

/-- Every element `symplecticOrderedBasis b hb s` equals the ordered Clifford product of `s.sort`
under `bProd b`. -/
theorem symplecticOrderedBasis_eq_prod_sort (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (s : Finset (Fin m ×ₗ Bool)) :
    symplecticOrderedBasis b hb s = ((s.sort.map (bProd b)).map (ι Q)).prod :=
  charFreeBasis_eq_prod_map_sort_of_lt_zero Q (bProd b)
    (symplecticBlockBilin_toQuadraticMap b hb) (symplecticBlockBilin_bProd_of_lt b) s

/-- Every element of `symplecticOrderedBasis` equals the ordered product of its `m` plane factors
`symplecticPlaneFactor Q b s i` (`i = 0, ..., m - 1`). -/
theorem symplecticOrderedBasis_eq_prod_planeFactor (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (s : Finset (Fin m ×ₗ Bool)) :
    symplecticOrderedBasis b hb s =
      ((List.finRange m).map (symplecticPlaneFactor Q b s)).prod := by
  have hsort : s.sort = (List.finRange m).flatMap fun i ↦
      (if toLex (i, false) ∈ s then [toLex (i, false)] else []) ++
      (if toLex (i, true) ∈ s then [toLex (i, true)] else []) := by
    set L := (List.finRange m).flatMap fun i ↦
      (if toLex (i, false) ∈ s then [toLex (i, false)] else []) ++
      (if toLex (i, true) ∈ s then [toLex (i, true)] else [])
    have hpiece : ∀ {i : Fin m} {u : Fin m ×ₗ Bool},
        u ∈ (if toLex (i, false) ∈ s then [toLex (i, false)] else []) ++
            (if toLex (i, true) ∈ s then [toLex (i, true)] else []) → (ofLex u).1 = i := by
      intro i u hu; rcases List.mem_append.mp hu with hu | hu <;> split_ifs at hu <;> simp_all
    have hsorted : L.Pairwise (· < ·) := List.pairwise_flatMap.mpr
      ⟨fun i _ ↦ by split_ifs <;> simp [Prod.Lex.lt_iff],
        (List.sortedLT_finRange m).pairwise.imp fun {i j} hij u hu v hv ↦
          Prod.Lex.lt_iff.mpr (Or.inl ((hpiece hu).symm ▸ (hpiece hv).symm ▸ hij))⟩
    have htoFinset : L.toFinset = s := by
      ext p
      simp only [L, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_append]
      refine ⟨by rintro ⟨i, hp | hp⟩ <;> split_ifs at hp <;> simp_all, fun hp ↦ ⟨(ofLex p).1, ?_⟩⟩
      rcases h : ofLex p with ⟨i, false | true⟩
      · left; have hp0 : p = toLex (i, false) := by rw [← toLex_ofLex p, h]
        subst hp0; simp [hp]
      · right; have hp0 : p = toLex (i, true) := by rw [← toLex_ofLex p, h]
        subst hp0; simp [hp]
    rw [← htoFinset]
    exact (List.toFinset_sort (· ≤ ·) hsorted.nodup).mpr (hsorted.imp le_of_lt)
  have hflat : ∀ (l : List (Fin m)) (g : Fin m → List (CliffordAlgebra Q)),
      (l.flatMap g).prod = (l.map fun a ↦ (g a).prod).prod := fun l g ↦ by
    induction l with
    | nil => simp
    | cons a t ih => rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ih]
  rw [symplecticOrderedBasis_eq_prod_sort b hb s, hsort, List.map_flatMap, List.map_flatMap, hflat]
  congr 1; refine List.map_congr_left fun i _ ↦ ?_
  simp only [symplecticPlaneFactor_def]; split_ifs <;> simp [bProd, sumEquivProdLex]

/-- The empty-subset element `symplecticOrderedBasis b hb ∅` equals `1`. -/
@[simp] theorem symplecticOrderedBasis_empty (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    symplecticOrderedBasis b hb ∅ = 1 := by
  simp [symplecticOrderedBasis]

/-- Paired index subset `{(i, false), (i, true) | i ∈ I}` corresponding to a subset of planes
`I : Finset (Fin m)`. -/
@[expose] def symplecticPairFinset (I : Finset (Fin m)) : Finset (Fin m ×ₗ Bool) :=
  I.biUnion fun i ↦ {toLex (i, false), toLex (i, true)}

/-- Image of the empty set under `symplecticPairFinset` is `∅`. -/
@[simp] theorem symplecticPairFinset_empty : symplecticPairFinset (m := m) ∅ = ∅ := rfl

/-- Membership criterion for `symplecticPairFinset I`. -/
@[simp, grind =] theorem mem_symplecticPairFinset {I : Finset (Fin m)} {p : Fin m ×ₗ Bool} :
    p ∈ symplecticPairFinset I ↔ (ofLex p).1 ∈ I := by
  simp only [symplecticPairFinset, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro ⟨i, hi, rfl | rfl⟩ <;> exact hi, fun hi ↦ ⟨(ofLex p).1, hi, ?_⟩⟩
  rcases hp : ofLex p with ⟨i, false | true⟩
  · left; rw [← hp]; rfl
  · right; rw [← hp]; rfl

/-- `symplecticPairFinset` is injective on plane subsets `I : Finset (Fin m)`. -/
theorem symplecticPairFinset_injective : Function.Injective (symplecticPairFinset (m := m)) :=
  fun I J hIJ ↦ Finset.ext fun i ↦ by
    simpa [mem_symplecticPairFinset] using Finset.ext_iff.mp hIJ (toLex (i, false))

end SymplecticOrderedBasis

end CliffordAlgebra
