module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Galois.SemilinearGroup.Basic
import PaperLib.FieldTheory.Galois.SemilinearGroup.CyclicIterate
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Hermitian Unitary Groups, Scalar Centers, Hyperbolic Transitions, and Frobenius Helpers

Finite general unitary groups on Hermitian spaces, orthonormal-basis transport to
`Matrix.unitaryGroup (Fin n) E`, identification of the scalar center of unitary groups over
finite fields with quadratic involution (`FiniteField.IsQuadraticInvolution (starRingEnd E)`),
explicit `2 × 2` orthonormal-to-hyperbolic transition matrices, and reusable Frobenius and
semidirect normalizer lemmas for unitary Singer cycle models.

## Main declarations

- `SingerCycle.hermitianUnitarySubgroup`, `SingerCycle.hermitianScalarHom`,
  `SingerCycle.hermitianScalarSubgroup`, `SingerCycle.hermitianUnitaryEquivMatrix`,
  `SingerCycle.unitaryScalarHom`, `SingerCycle.unitaryScalarSubgroup`,
  `SingerCycle.unitaryScalarSubgroup_eq_center`, `SingerCycle.hermitianScalarSubgroup_eq_center`,
  `SingerCycle.exists_orthonormal_basis_hermitian`
- `SingerCycle.hyperbolicMatrixTwo`, `SingerCycle.hyperbolicTransitionOdd`,
  `SingerCycle.hyperbolicTransitionCharTwo`,
  `SingerCycle.exists_relNorm_eq_neg_one_and_trace_ne_zero`
- `SingerCycle.qFrobEquiv`, `SingerCycle.qSqFrobAlgEquiv`, `SingerCycle.orderOf_qSqFrobAlgEquiv`,
  `SingerCycle.eq_pow_of_minpoly_root`, `SingerCycle.semidirect_exists_rep`,
  `SingerCycle.semidirect_card`, `SingerCycle.prime_order_exponent_dvd`,
  `SingerCycle.semidirect_natCard_isConj_inter_le`
- `SingerCycle.unitary_galoisField_two_two_witness`
-/

@[expose] public section

namespace SingerCycle

open scoped Matrix

/-! ### 1. Hermitian Unitary Groups, Scalar Center, Orthonormal Bases, and 2×2 Transitions -/

section HermitianUnitary

variable {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]

/-- The unitary subgroup of `V ≃ₗ[E] V` preserving `Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E`. -/
def hermitianUnitarySubgroup (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) : Subgroup (V ≃ₗ[E] V) where
  carrier := {g | ∀ u v, Φ (g u) (g v) = Φ u v}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh u v := (hg (h u) (h v)).trans (hh u v)
  inv_mem' {g} hg u v := by simpa using (hg (g.symm u) (g.symm v)).symm

@[simp, grind =]
theorem mem_hermitianUnitarySubgroup_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {g : V ≃ₗ[E] V} :
    g ∈ hermitianUnitarySubgroup Φ ↔ ∀ u v, Φ (g u) (g v) = Φ u v := Iff.rfl

/-- Scalar-multiplication embedding `unitary E →* hermitianUnitarySubgroup Φ`. -/
def hermitianScalarHom (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    unitary E →* hermitianUnitarySubgroup Φ where
  toFun u :=
    ⟨{ toFun := fun v ↦ (u : E) • v, invFun := fun v ↦ star (u : E) • v
       left_inv := fun v ↦ by dsimp only; rw [smul_smul, u.property.1, one_smul]
       right_inv := fun v ↦ by dsimp only; rw [smul_smul, u.property.2, one_smul]
       map_add' := fun x y ↦ smul_add (u : E) x y
       map_smul' := fun c x ↦ by simp only [RingHom.id_apply]; rw [smul_comm] },
      fun x y ↦ by
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul]
        rw [← mul_assoc, u.property.1, one_mul]⟩
  map_one' := by ext v; simp
  map_mul' _ _ := by
    ext v
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Submonoid.coe_mul, mul_smul]

@[simp, grind =]
theorem hermitianScalarHom_apply (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (u : unitary E) (v : V) :
    (hermitianScalarHom Φ u).val v = (u : E) • v := rfl

/-- The scalar subgroup `{u • id | u ∈ unitary E}` of `hermitianUnitarySubgroup Φ`. -/
def hermitianScalarSubgroup (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    Subgroup (hermitianUnitarySubgroup Φ) := (hermitianScalarHom Φ).range

@[simp, grind =]
theorem mem_hermitianScalarSubgroup_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {g : hermitianUnitarySubgroup Φ} :
    g ∈ hermitianScalarSubgroup Φ ↔ ∃ u : unitary E, hermitianScalarHom Φ u = g := Iff.rfl

/-- Every norm-one scalar lies in `Subgroup.center (hermitianUnitarySubgroup Φ)`. -/
theorem hermitianScalarSubgroup_le_center (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    hermitianScalarSubgroup Φ ≤ Subgroup.center (hermitianUnitarySubgroup Φ) := by
  rintro _ ⟨u, rfl⟩; rw [Subgroup.mem_center_iff]; intro g; ext v; simp [map_smul]

/-- Orthonormal-basis group isomorphism `hermitianUnitarySubgroup Φ ≃* Matrix.unitaryGroup`. -/
noncomputable def hermitianUnitaryEquivMatrix {n : ℕ} {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (b : Module.Basis (Fin n) E V)
    (hb : ∀ i j, Φ (b i) (b j) = if i = j then 1 else 0) :
    hermitianUnitarySubgroup Φ ≃* Matrix.unitaryGroup (Fin n) E where
  toFun g :=
    ⟨LinearMap.toMatrix b b g.val.toLinearMap, by
      rw [Matrix.mem_unitaryGroup_iff']; ext i j
      have hcalc : Φ (g.val (b j)) (g.val (b i)) = ∑ k : Fin n,
          star (LinearMap.toMatrix b b g.val.toLinearMap k i) *
            LinearMap.toMatrix b b g.val.toLinearMap k j := by
        conv_lhs => rw [← b.sum_repr (g.val (b j)), ← b.sum_repr (g.val (b i))]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hb]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]
        simp [LinearMap.toMatrix_apply]
      have hΦ := hcalc.symm.trans (g.property (b j) (b i))
      rw [hb] at hΦ
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
      exact hΦ.trans (by by_cases h : i = j <;> simp [h, eq_comm])⟩
  invFun M :=
    ⟨LinearEquiv.ofLinearMap (Matrix.toLin b b M.val) (Matrix.toLin b b M⁻¹.val)
      (by rw [← Matrix.toLin_mul, show M.val * M⁻¹.val = 1 from M.property.2, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, show M⁻¹.val * M.val = 1 from M.property.1, Matrix.toLin_one]),
      fun u v ↦ by
        rw [← b.sum_repr u, ← b.sum_repr v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, LinearEquiv.coe_ofLinearMap]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦
          congrArg _ ?_)
        rw [Matrix.toLin_self, Matrix.toLin_self, hb i j]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hb]
        have hentry := congrFun (congrFun M.property.1 j) i
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
        have hsum : (∑ k : Fin n, star (M.val k j) *
            ∑ l : Fin n, M.val l i * if l = k then 1 else 0) =
            ∑ k : Fin n, star (M.val k j) * M.val k i := by
          refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
          rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]
          simp
        exact hsum.trans (hentry.trans (by by_cases h : i = j <;> simp [h, Ne.symm]))⟩
  left_inv g := by ext v; exact LinearMap.congr_fun (Matrix.toLin_toMatrix b b g.val.toLinearMap) v
  right_inv M := by ext i j; exact congrFun (congrFun (LinearMap.toMatrix_toLin b b M.val) i) j
  map_mul' _ _ := by ext i j; exact congrFun (congrFun (LinearMap.toMatrix_comp b b b _ _) i) j

@[simp, grind =]
theorem coe_hermitianUnitaryEquivMatrix_apply {n : ℕ} {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (b : Module.Basis (Fin n) E V) (hb : ∀ i j, Φ (b i) (b j) = if i = j then 1 else 0)
    (g : hermitianUnitarySubgroup Φ) :
    (hermitianUnitaryEquivMatrix b hb g : Matrix (Fin n) (Fin n) E) =
      LinearMap.toMatrix b b g.val.toLinearMap := rfl

@[simp, grind =]
theorem coe_hermitianUnitaryEquivMatrix_symm_apply {n : ℕ} {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (b : Module.Basis (Fin n) E V) (hb : ∀ i j, Φ (b i) (b j) = if i = j then 1 else 0)
    (M : Matrix.unitaryGroup (Fin n) E) (v : V) :
    ((hermitianUnitaryEquivMatrix b hb).symm M).val v = Matrix.toLin b b M.val v := rfl

end HermitianUnitary

section MatrixScalarCenter

variable (n : ℕ) (E : Type*) [CommRing E] [StarRing E]

/-- Scalar-matrix embedding `unitary E →* Matrix.unitaryGroup (Fin n) E`. -/
def unitaryScalarHom : unitary E →* Matrix.unitaryGroup (Fin n) E where
  toFun u := ⟨Matrix.scalar (Fin n) (u : E), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.star_apply,
          u.property.2]
    · simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.star_apply, h]⟩
  map_one' := by ext i j; simp [Matrix.scalar_apply]
  map_mul' _ _ := by ext i j; simp [Matrix.scalar_apply]

@[simp, grind =]
theorem coe_unitaryScalarHom_apply (u : unitary E) :
    (unitaryScalarHom n E u : Matrix (Fin n) (Fin n) E) = Matrix.scalar (Fin n) (u : E) := rfl

/-- The scalar subgroup of `Matrix.unitaryGroup (Fin n) E`. -/
def unitaryScalarSubgroup : Subgroup (Matrix.unitaryGroup (Fin n) E) :=
  (unitaryScalarHom n E).range

@[simp, grind =]
theorem mem_unitaryScalarSubgroup_iff {M : Matrix.unitaryGroup (Fin n) E} :
    M ∈ unitaryScalarSubgroup n E ↔ ∃ u : unitary E, unitaryScalarHom n E u = M := Iff.rfl

end MatrixScalarCenter

/-- The scalar-matrix embedding `unitaryScalarHom n E` is injective whenever `1 ≤ n`. -/
theorem unitaryScalarHom_injective {n : ℕ} {E : Type*} [CommRing E] [StarRing E] (hn : 1 ≤ n) :
    Function.Injective (unitaryScalarHom n E) := fun _ _ h ↦
  Subtype.ext <| by
    simpa [Matrix.scalar_apply] using
      congrArg (fun M : Matrix.unitaryGroup (Fin n) E ↦ M.val ⟨0, hn⟩ ⟨0, hn⟩) h

/-- `hermitianUnitaryEquivMatrix` sends `hermitianScalarSubgroup` to `unitaryScalarSubgroup`. -/
theorem map_hermitianScalarSubgroup_eq_unitaryScalarSubgroup {n : ℕ} {E V : Type*} [Field E]
    [StarRing E] [AddCommGroup V] [Module E V] {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (b : Module.Basis (Fin n) E V) (hb : ∀ i j, Φ (b i) (b j) = if i = j then 1 else 0) :
    (hermitianScalarSubgroup Φ).map (hermitianUnitaryEquivMatrix b hb).toMonoidHom =
      unitaryScalarSubgroup n E := by
  ext M; simp only [Subgroup.mem_map, mem_hermitianScalarSubgroup_iff,
    mem_unitaryScalarSubgroup_iff, MulEquiv.coe_toMonoidHom]
  have hmap (u : unitary E) : hermitianUnitaryEquivMatrix b hb (hermitianScalarHom Φ u) =
      unitaryScalarHom n E u := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, LinearMap.toMatrix_apply,
      Finsupp.single_apply]
  exact ⟨fun ⟨_, ⟨u, rfl⟩, hEq⟩ ↦ ⟨u, hEq ▸ (hmap u).symm⟩,
    fun ⟨u, hEq⟩ ↦ ⟨hermitianScalarHom Φ u, ⟨u, rfl⟩, hEq ▸ hmap u⟩⟩

section FiniteFieldUnitaryCenterAndBasis

variable {E : Type*} [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]

/-- `Nat.card (unitary E) = q + 1`, where `q = |Fix(star)|`. -/
theorem natCard_unitary_eq :
    Nat.card (unitary E) = Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) + 1 := by
  have heq : unitary E ≃ {x : E // (starRingEnd E).relNorm hinv.involutive x = 1} :=
    { toFun := fun u ↦ ⟨u.val, Subtype.ext (by
        simp [RingHom.coe_relNorm_apply, starRingEnd_apply])⟩
      invFun := fun x ↦ ⟨x.val, by
        have hx : x.val * star x.val = 1 := by
          simpa [RingHom.coe_relNorm_apply, starRingEnd_apply] using congrArg Subtype.val x.property
        exact ⟨by rwa [mul_comm], hx⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]
  exact FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero
    (σ := starRingEnd E) one_ne_zero

/-- For `1 ≤ n`, the unitary scalar subgroup has cardinality `q + 1`, where `q = |Fix(star)|`. -/
theorem natCard_unitaryScalarSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (unitaryScalarSubgroup n E) =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) + 1 := by
  rw [unitaryScalarSubgroup, MonoidHom.range_eq_map,
    Subgroup.card_map_of_injective (unitaryScalarHom_injective hn), Subgroup.card_top,
    natCard_unitary_eq]

/-- For every `1 ≤ n`, `Subgroup.center (Matrix.unitaryGroup (Fin n) E)` equals
`unitaryScalarSubgroup n E`. -/
theorem unitaryScalarSubgroup_eq_center {n : ℕ} (hn : 1 ≤ n) :
    unitaryScalarSubgroup n E = Subgroup.center (Matrix.unitaryGroup (Fin n) E) := by
  refine le_antisymm ?_ fun A hA ↦ ?_
  · rintro _ ⟨u, rfl⟩; rw [Subgroup.mem_center_iff]; intro A; ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · rw [Subgroup.mem_center_iff] at hA
    obtain ⟨ω, hω_norm, hω_ne⟩ :=
      FiniteField.IsQuadraticInvolution.exists_relNorm_eq_one_and_map_ne_self (σ := starRingEnd E)
    have hω_u : ω * star ω = 1 := by
      simpa [RingHom.coe_relNorm_apply, starRingEnd_apply] using congrArg Subtype.val hω_norm
    have hoff : ∀ i j : Fin n, i ≠ j → A.val i j = 0 := fun i j hij ↦ by
      let d : Fin n → E := fun k ↦ if k = i then ω else 1
      have hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) E := by
        rw [Matrix.diagonal_mem_unitary]
        refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;>
          by_cases hk : k = i <;> simp [d, hk, hω_u, mul_comm]
      have hc := congrArg (fun M : Matrix.unitaryGroup (Fin n) E ↦ M.val i j)
        (hA ⟨Matrix.diagonal d, hd⟩)
      simp only [Matrix.UnitaryGroup.mul_val, Matrix.diagonal_mul, Matrix.mul_diagonal, d,
        ↓reduceIte, hij.symm] at hc
      have hmul : (ω - 1) * A.val i j = 0 := by linear_combination hc
      exact (mul_eq_zero.mp hmul).resolve_left
        (sub_ne_zero.mpr fun h1 ↦ hω_ne (by rw [h1, map_one]))
    have hdiag : ∀ i j : Fin n, A.val i i = A.val j j := fun i j ↦ by
      by_cases hij : i = j
      · rw [hij]
      · let P : Matrix (Fin n) (Fin n) E := (Equiv.swap i j).permMatrix E
        have hP : P ∈ Matrix.unitaryGroup (Fin n) E := by
          rw [Matrix.mem_unitaryGroup_iff]; ext a b
          simp only [P, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
            Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
            Option.some.injEq]
          rw [Finset.sum_eq_single (Equiv.swap i j a)
            (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : Equiv.swap i j b ≠ Equiv.swap i j a :=
              fun h ↦ hab ((Equiv.swap i j).injective h.symm)
            simp [hab, hne]
        have hc := congrArg (fun M : Matrix.unitaryGroup (Fin n) E ↦ M.val i j) (hA ⟨P, hP⟩)
        simp only [Matrix.UnitaryGroup.mul_val, P, Matrix.mul_apply, Equiv.Perm.permMatrix,
          PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq] at hc
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by
              simp [show Equiv.swap i j i = j from Equiv.swap_apply_left i j, hxj.symm]) (by simp),
            Finset.sum_eq_single i (fun x _ hxi ↦ by
              simp [show Equiv.swap i j x ≠ j from fun h ↦
                hxi ((Equiv.swap i j).injective (by simpa using h))]) (by simp)] at hc
        simpa using hc.symm
    let i₀ : Fin n := ⟨0, hn⟩
    have hu : A.val i₀ i₀ ∈ unitary E := by
      have h1 := congrFun (congrFun A.property.2 i₀) i₀
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single i₀ (fun k _ hki ↦ by rw [hoff i₀ k hki.symm, zero_mul]) (by simp)]
        at h1
      exact ⟨by rwa [mul_comm], h1⟩
    refine ⟨⟨A.val i₀ i₀, hu⟩, ?_⟩
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply, hdiag i₀ i]
    · simp [Matrix.scalar_apply, hij, hoff i j hij]

/-- Every nondegenerate Hermitian form on a finite-dimensional space over a finite field with
quadratic involution admits an orthonormal basis. -/
theorem exists_orthonormal_basis_hermitian {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) :
    ∃ b : Module.Basis (Fin (Module.finrank E V)) E V,
      ∀ i j, Φ (b i) (b j) = if i = j then 1 else 0 := by
  suffices h : ∀ (m : ℕ) (W : Type _) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (Ψ : W →ₗ[E] W →ₛₗ[starRingEnd E] E),
      Module.finrank E W = m → Ψ.flip.IsSymm → Ψ.SeparatingLeft →
      ∃ b : Module.Basis (Fin m) E W, ∀ i j, Ψ (b i) (b j) = if i = j then 1 else 0 from
    h (Module.finrank E V) V Φ rfl hHerm hND
  intro m; induction m with
  | zero =>
    intro W _ _ _ Ψ hm _ _
    have : Subsingleton W := Module.finrank_zero_iff.mp hm
    exact ⟨Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type
      fun w _ ↦ Subsingleton.elim w 0 ▸ Submodule.zero_mem _, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro W _ _ _ Ψ hm hH hS
    have : Nontrivial W := (Module.finrank_pos_iff (R := E)).mp (by omega)
    obtain ⟨x, hx0⟩ := exists_ne (0 : W)
    have hex_noniso : ∃ v : W, Ψ v v ≠ 0 := by
      by_cases hxx : Ψ x x ≠ 0
      · exact ⟨x, hxx⟩
      · push Not at hxx
        have hnotall : ¬ ∀ y : W, Ψ x y = 0 := fun hall ↦ hx0 (hS x hall)
        push Not at hnotall; obtain ⟨y₀, hy₀⟩ := hnotall
        let y : W := star (Ψ x y₀)⁻¹ • y₀
        have hxy : Ψ x y = 1 := by
          simp [y, LinearMap.map_smulₛₗ, starRingEnd_apply, inv_mul_cancel₀ hy₀]
        by_cases hyy : Ψ y y ≠ 0
        · exact ⟨y, hyy⟩
        · push Not at hyy
          have hyx : Ψ y x = 1 := by
            have h1 := hH.eq y x
            simp only [LinearMap.flip_apply, starRingEnd_apply, hxy, star_one] at h1
            exact h1.symm
          obtain ⟨c, hc⟩ :=
            FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := starRingEnd E) 1
          have hc' : c + star c = 1 := by
            simpa [RingHom.coe_relTrace_apply, starRingEnd_apply] using congrArg Subtype.val hc
          refine ⟨c • x + y, ?_⟩
          have heval : Ψ (c • x + y) (c • x + y) = c + star c := by
            simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
              LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hxx, hyy, hxy, hyx, mul_zero,
              mul_one, zero_add, add_zero, add_comm]
          rw [heval, hc']; exact one_ne_zero
    obtain ⟨v, hv⟩ := hex_noniso
    have hv_fix : (Ψ v v)⁻¹ ∈ (starRingEnd E).eqLocusField (RingHom.id E) := by
      rw [RingHom.mem_eqLocusField, map_inv₀, RingHom.id_apply]; exact congrArg Inv.inv (hH.eq v v)
    obtain ⟨a, ha⟩ :=
      FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := starRingEnd E) ⟨(Ψ v v)⁻¹, hv_fix⟩
    have ha' : a * star a = (Ψ v v)⁻¹ := by
      simpa [RingHom.coe_relNorm_apply, starRingEnd_apply] using congrArg Subtype.val ha
    let e₀ : W := a • v
    have he₀ : Ψ e₀ e₀ = 1 := by
      simp only [e₀, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
        smul_eq_mul]
      rw [← mul_assoc, mul_comm (star a), ha', inv_mul_cancel₀ hv]
    let U : Submodule E W := (E ∙ e₀).orthogonalBilin Ψ
    have hproj_mem (z : W) : z - Ψ z e₀ • e₀ ∈ U := by
      rw [Submodule.mem_orthogonalBilin_span]; rintro w rfl
      simp only [map_sub, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, he₀, mul_one]
      have hsym := hH.eq e₀ z; simp only [LinearMap.flip_apply, starRingEnd_apply] at hsym
      rw [hsym, sub_self]
    have hcompl : IsCompl (E ∙ e₀) U :=
      ⟨disjoint_iff.mpr (LinearMap.span_singleton_inf_orthogonal_eq_bot Ψ e₀ (by simp [he₀])),
       codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ by
        rw [show z = Ψ z e₀ • e₀ + (z - Ψ z e₀ • e₀) by abel]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          (hproj_mem z))⟩
    have hfinU : Module.finrank E U = m := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at he₀), hm] at hadd; omega
    have hu_ortho (u : U) : Ψ u.val e₀ = 0 := by
      have h0 : Ψ e₀ u.val = 0 := u.property e₀ (Submodule.subset_span rfl)
      have h1 := hH.eq u.val e₀
      simp only [LinearMap.flip_apply, starRingEnd_apply, h0, star_zero] at h1
      exact h1.symm
    have hSU : (Ψ.domRestrict₁₂ U U).SeparatingLeft := fun u hu ↦ Subtype.ext <| hS u.val fun z ↦ by
      rw [show z = Ψ z e₀ • e₀ + (z - Ψ z e₀ • e₀) by abel, map_add, LinearMap.map_smulₛₗ,
        starRingEnd_apply, smul_eq_mul, hu_ortho u, mul_zero, zero_add]
      exact hu ⟨z - Ψ z e₀ • e₀, hproj_mem z⟩
    obtain ⟨bU, hbU⟩ := ih U (Ψ.domRestrict₁₂ U U) hfinU ⟨fun u₁ u₂ ↦ hH.eq u₁.val u₂.val⟩ hSU
    let vfam : Fin (m + 1) → W := Fin.cons e₀ (fun i ↦ (bU i : W))
    have hortho : ∀ i j : Fin (m + 1), Ψ (vfam i) (vfam j) = if i = j then 1 else 0 := fun i j ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [vfam, he₀]
      · simp only [vfam, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact (bU j').property e₀ (Submodule.subset_span rfl)
      · simp only [vfam, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        exact hu_ortho (bU i')
      · simp only [vfam, Fin.cons_succ, Fin.succ_inj]; exact hbU i' j'
    have hli : LinearIndependent E vfam :=
      LinearMap.linearIndependent_of_isOrthoᵢ (B := Ψ)
        (fun i j hij ↦ by simp [Function.onFun, hortho i j, hij])
        (fun i ↦ by simp [hortho i i])
    exact ⟨Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, hm])).ge, fun i j ↦ by simp [hortho i j]⟩

/-- For a nondegenerate Hermitian form on a nontrivial finite-dimensional space `V`,
`hermitianScalarSubgroup Φ` equals `Subgroup.center (hermitianUnitarySubgroup Φ)`. -/
theorem hermitianScalarSubgroup_eq_center {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [Nontrivial V] {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) :
    hermitianScalarSubgroup Φ = Subgroup.center (hermitianUnitarySubgroup Φ) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hHerm hND
  let e := hermitianUnitaryEquivMatrix b hb
  refine Subgroup.map_injective (f := e.toMonoidHom) e.injective ?_
  rw [map_hermitianScalarSubgroup_eq_unitaryScalarSubgroup b hb,
    unitaryScalarSubgroup_eq_center Module.finrank_pos]
  ext M; simp only [Subgroup.mem_center_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  refine ⟨fun hM ↦ ⟨e.symm M, fun g ↦ e.injective (by simp [hM (e g)]), e.apply_symm_apply M⟩,
    fun ⟨g, hg, hEq⟩ N ↦ ?_⟩
  subst hEq; obtain ⟨k, rfl⟩ := e.surjective N; rw [← map_mul, ← map_mul, hg k]

end FiniteFieldUnitaryCenterAndBasis

section HyperbolicTransitions

variable {E : Type*} [Field E]

/-- The standard `2 × 2` hyperbolic form matrix `[[0, 1], [1, 0]]`. -/
def hyperbolicMatrixTwo (E : Type*) [Zero E] [One E] : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

@[simp, grind =]
theorem hyperbolicMatrixTwo_apply (E : Type*) [Zero E] [One E] (i j : Fin 2) :
    hyperbolicMatrixTwo E i j = if i = j then 0 else 1 := rfl

/-- The `2 × 2` orthonormal-to-hyperbolic transition matrix in odd characteristic. -/
def hyperbolicTransitionOdd (α : E) : Matrix (Fin 2) (Fin 2) E :=
  (2 : E)⁻¹ • Matrix.of fun i j ↦ if i = j then 1 + α else 1 - α

@[simp, grind =]
theorem hyperbolicTransitionOdd_apply (α : E) (i j : Fin 2) :
    hyperbolicTransitionOdd α i j = (2 : E)⁻¹ * if i = j then 1 + α else 1 - α := rfl

/-- In odd characteristic, `hyperbolicTransitionOdd α` conjugates the identity form to
`hyperbolicMatrixTwo E` whenever `α * star α = -1`. -/
theorem hyperbolicTransitionOdd_mul_conjTranspose [StarRing E] {α : E} (h2 : (2 : E) ≠ 0)
    (hα : α * star α = -1) :
    hyperbolicTransitionOdd α * (hyperbolicTransitionOdd α)ᴴ = hyperbolicMatrixTwo E := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hyperbolicTransitionOdd_apply,
      Matrix.conjTranspose_apply, hyperbolicMatrixTwo_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, star_mul', star_inv₀, star_ofNat,
      star_add, star_sub, star_one] <;> field_simp [h2]
  · linear_combination 2 * hα
  · linear_combination -2 * hα
  · linear_combination -2 * hα
  · linear_combination 2 * hα

/-- The determinant of `hyperbolicTransitionOdd α` is `α` when `(2 : E) ≠ 0`. -/
theorem det_hyperbolicTransitionOdd {α : E} (h2 : (2 : E) ≠ 0) :
    (hyperbolicTransitionOdd α).det = α := by
  rw [Matrix.det_fin_two]
  simp only [hyperbolicTransitionOdd_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  field_simp [h2]; ring

/-- In odd characteristic, there exists `α : E` with `α * star α = -1` and `α + star α ≠ 0`. -/
theorem exists_relNorm_eq_neg_one_and_trace_ne_zero [Finite E] [StarRing E]
    [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)] (h2 : (2 : E) ≠ 0) :
    ∃ α : E, α * star α = -1 ∧ α + star α ≠ 0 := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have hE : Nat.card E = q ^ 2 :=
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)
  obtain ⟨k, hk⟩ : Odd q := by
    by_contra heven; obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp heven
    have h2dvd : 2 ∣ Nat.card E := by rw [hE, hk]; exact ⟨2 * k ^ 2, by ring⟩
    obtain ⟨p, _⟩ := CharP.exists E; have hp := CharP.char_is_prime E p
    have : Fact p.Prime := ⟨hp⟩; let _ := Fintype.ofFinite E
    obtain ⟨m, _, hc⟩ := FiniteField.card E p
    rw [Nat.card_eq_fintype_card, hc] at h2dvd
    have : CharP E 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)) ▸ inferInstance
    exact h2 (by simpa using CharP.cast_eq_zero E 2)
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf θ = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_units, hE]
  have hexp : k * (q + 1) * 2 = q ^ 2 - 1 := by
    zify [show 1 ≤ q ^ 2 by nlinarith]; rw [show (q : ℤ) = 2 * k + 1 by omega]; ring
  let αu : Eˣ := θ ^ k
  have hnorm : (αu : E) * star (αu : E) = -1 := by
    rw [← starRingEnd_apply,
      FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := starRingEnd E),
      ← pow_succ', show (αu : E) ^ (q + 1) = ((θ ^ (k * (q + 1)) : Eˣ) : E) by
        simp [αu, pow_mul]]
    have hsq : (θ ^ (k * (q + 1))) ^ 2 = 1 := by
      rw [← pow_mul, hexp, ← hord, pow_orderOf_eq_one]
    have hne1 : θ ^ (k * (q + 1)) ≠ 1 := fun h1 ↦ by
      have := Nat.le_of_dvd (by nlinarith) (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1)
      nlinarith [hexp]
    exact (mul_self_eq_one_iff.mp (by simpa [sq] using congrArg Units.val hsq)).resolve_left
      fun h1 ↦ hne1 (Units.ext h1)
  refine ⟨(αu : E), hnorm, fun htr ↦ ?_⟩
  rw [eq_neg_of_add_eq_zero_right htr, mul_neg, neg_inj] at hnorm
  have hdvd : q ^ 2 - 1 ∣ k * 2 := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_mul]
    exact Units.ext (by simpa [αu, sq] using hnorm)
  have := Nat.le_of_dvd (by omega : 0 < k * 2) hdvd; nlinarith

/-- The `2 × 2` orthonormal-to-hyperbolic transition matrix in characteristic `2`. -/
def hyperbolicTransitionCharTwo (β : E) : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of fun i j ↦ if i = j then (β + 1)⁻¹ else β * (β + 1)⁻¹

@[simp, grind =]
theorem hyperbolicTransitionCharTwo_apply (β : E) (i j : Fin 2) :
    hyperbolicTransitionCharTwo β i j = if i = j then (β + 1)⁻¹ else β * (β + 1)⁻¹ := rfl

/-- In characteristic `2`, `hyperbolicTransitionCharTwo β` conjugates the identity form to
`hyperbolicMatrixTwo E` whenever `β * star β = 1` and `β ≠ 1`. -/
theorem hyperbolicTransitionCharTwo_mul_conjTranspose [StarRing E] {β : E} (h2 : (2 : E) = 0)
    (hβ : β * star β = 1) (hβ1 : β ≠ 1) :
    hyperbolicTransitionCharTwo β * (hyperbolicTransitionCharTwo β)ᴴ = hyperbolicMatrixTwo E := by
  have hadd_self (x : E) : x + x = 0 := by rw [← two_mul, h2, zero_mul]
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hβ; exact zero_ne_one hβ
  have hβ1_ne : β + 1 ≠ 0 := fun h0 ↦ by
    have h := congrArg (· + 1) h0
    rw [add_assoc, hadd_self 1, add_zero, zero_add] at h
    exact hβ1 h
  have h1β_ne : 1 + β ≠ 0 := by rwa [add_comm]
  have hstar_β : star β = β⁻¹ := mul_left_cancel₀ hβ0 (by rw [hβ, mul_inv_cancel₀ hβ0])
  have hinv : β⁻¹ + 1 ≠ 0 := fun h0 ↦ hβ1_ne (by simpa [hstar_β] using congrArg star h0)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hyperbolicTransitionCharTwo_apply,
      Matrix.conjTranspose_apply, hyperbolicMatrixTwo_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, star_mul', star_inv₀, star_add,
      star_one, hstar_β] <;> field_simp [hβ1_ne, h1β_ne, hinv, hβ0]
  · linear_combination β * h2
  · linear_combination -β * h2
  · linear_combination -β * h2
  · linear_combination β * h2

/-- In characteristic `2`, `hyperbolicTransitionCharTwo β` has determinant `1` for `β ≠ 1`. -/
theorem det_hyperbolicTransitionCharTwo {β : E} (h2 : (2 : E) = 0) (hβ1 : β ≠ 1) :
    (hyperbolicTransitionCharTwo β).det = 1 := by
  have h11 : (1 : E) + 1 = 0 := by rw [← two_mul, h2, zero_mul]
  have hβ1_ne : β + 1 ≠ 0 := fun h0 ↦ by
    have h := congrArg (· + 1) h0
    rw [add_assoc, h11, add_zero, zero_add] at h
    exact hβ1 h
  rw [Matrix.det_fin_two]
  simp only [hyperbolicTransitionCharTwo_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  field_simp [hβ1_ne]
  linear_combination (-β ^ 2 - β) * h2

end HyperbolicTransitions

/-! ### 2. Frobenius and Semidirect Normalizer Helpers -/

/-- The fixed field of `starRingEnd E` has cardinality a power of `ringChar E`. -/
theorem exists_natCard_fixed_eq_pow_char (E : Type*) [Field E] [Finite E] [StarRing E] :
    ∃ d : ℕ, Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = (ringChar E) ^ d := by
  let K := (starRingEnd E).eqLocusField (RingHom.id E)
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  have : CharP E (ringChar E) := ringChar.charP E
  have : CharP K (ringChar E) :=
    (RingHom.charP_iff_charP K.subtype (ringChar E)).mpr inferInstance
  let _ := Fintype.ofFinite K
  obtain ⟨d, _, hd⟩ := FiniteField.card K (ringChar E)
  exact ⟨d.val, by rw [Nat.card_eq_fintype_card, hd]⟩

section FrobeniusBasic

variable (E L : Type*) [Field E] [Finite E] [StarRing E] [Field L] [Finite L] [Algebra E L]

/-- The `q`-power Frobenius ring automorphism `x ↦ x ^ q` of `L` (`q = |Fix(star)|`). -/
noncomputable def qFrobEquiv : L ≃+* L := by
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  have : CharP E (ringChar E) := ringChar.charP E
  have : CharP L (ringChar E) :=
    charP_of_injective_algebraMap (algebraMap E L).injective (ringChar E)
  exact RingEquiv.ofBijective
    (iterateFrobenius L (ringChar E) (exists_natCard_fixed_eq_pow_char E).choose)
    (Finite.injective_iff_bijective.mp
      (iterateFrobenius L (ringChar E) (exists_natCard_fixed_eq_pow_char E).choose).injective)

theorem qFrobEquiv_apply (x : L) :
    qFrobEquiv E L x = x ^ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) := by
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  have : CharP E (ringChar E) := ringChar.charP E
  have : CharP L (ringChar E) :=
    charP_of_injective_algebraMap (algebraMap E L).injective (ringChar E)
  rw [qFrobEquiv, RingEquiv.ofBijective_apply, iterateFrobenius_def,
    ← (exists_natCard_fixed_eq_pow_char E).choose_spec]

private lemma ringEquiv_mul_apply {R : Type*} [Ring R] (e₁ e₂ : R ≃+* R) (x : R) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

theorem qFrobEquiv_pow_apply (k : ℕ) (x : L) :
    (qFrobEquiv E L ^ k) x = x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ringEquiv_mul_apply, qFrobEquiv_apply, ih, ← pow_mul, mul_comm _ (Nat.card _),
      ← pow_succ']

end FrobeniusBasic

section FrobeniusHelpers

variable (E L : Type*) [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [Field L] [Finite L] [Algebra E L]

/-- `qFrobEquiv E L` acts on `algebraMap E L c` by applying `star`. -/
theorem qFrobEquiv_algebraMap (c : E) :
    qFrobEquiv E L (algebraMap E L c) = algebraMap E L (star c) := by
  rw [qFrobEquiv_apply, ← map_pow,
    ← FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := starRingEnd E),
    starRingEnd_apply]

/-- `qFrobEquiv E L` intertwines `Algebra.trace E L` with `star`. -/
theorem trace_qFrobEquiv (x : L) :
    Algebra.trace E L (qFrobEquiv E L x) = star (Algebra.trace E L x) := by
  apply (algebraMap E L).injective
  rw [← qFrobEquiv_algebraMap E L, FiniteField.algebraMap_trace_eq_sum_pow,
    FiniteField.algebraMap_trace_eq_sum_pow, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qFrobEquiv_apply, qFrobEquiv_apply, ← pow_mul, ← pow_mul, mul_comm]

/-- `Nat.card L = q ^ (2 * [L : E])`, where `q = |Fix(star)|`. -/
theorem natCard_L_eq :
    Nat.card L =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * Module.finrank E L) := by
  rw [Module.natCard_eq_pow_finrank (K := E) (V := L),
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E),
    ← pow_mul]

/-- The `q^2`-power Frobenius `E`-algebra automorphism `x ↦ x ^ q^2` of `L`. -/
noncomputable def qSqFrobAlgEquiv : Gal(L/E) :=
  AlgEquiv.ofCommutes (qFrobEquiv E L ^ 2) fun c ↦ by
    rw [sq, ringEquiv_mul_apply, qFrobEquiv_algebraMap, qFrobEquiv_algebraMap, star_star]

@[simp, grind =]
theorem qSqFrobAlgEquiv_apply (x : L) :
    qSqFrobAlgEquiv E L x =
      x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ 2) :=
  qFrobEquiv_pow_apply E L 2 x

theorem qSqFrobAlgEquiv_pow_apply (k : ℕ) (x : L) :
    (qSqFrobAlgEquiv E L ^ k) x =
      x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, qSqFrobAlgEquiv_apply, ih, ← pow_mul, ← pow_add,
      show 2 * k + 2 = 2 * (k + 1) by ring]

/-- The `q^2`-power Frobenius automorphism `qSqFrobAlgEquiv E L` has order `[L : E]`. -/
theorem orderOf_qSqFrobAlgEquiv : orderOf (qSqFrobAlgEquiv E L) = Module.finrank E L := by
  refine (orderOf_eq_iff Module.finrank_pos).mpr ⟨?_, fun j hj hpos h1 ↦ ?_⟩
  · ext x; rw [qSqFrobAlgEquiv_pow_apply, AlgEquiv.one_apply, ← natCard_L_eq E L]
    let _ := Fintype.ofFinite L; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  · have hsub : (⊤ : IntermediateField E L) ≤ IntermediateField.frobeniusPow E L j := fun x _ ↦
      IntermediateField.mem_frobeniusPow.mpr (by
        have hx := DFunLike.congr_fun h1 x
        rw [qSqFrobAlgEquiv_pow_apply, AlgEquiv.one_apply] at hx
        rwa [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
          (σ := starRingEnd E), ← pow_mul])
    have hdeg := Submodule.finrank_mono (show (⊤ : IntermediateField E L).toSubmodule ≤
      (IntermediateField.frobeniusPow E L j).toSubmodule from hsub)
    change Module.finrank E (⊤ : IntermediateField E L) ≤
      Module.finrank E (IntermediateField.frobeniusPow E L j) at hdeg
    rw [IntermediateField.finrank_top', IntermediateField.finrank_frobeniusPow] at hdeg
    have := Nat.gcd_le_left (Module.finrank E L) hpos; omega

end FrobeniusHelpers

section SemidirectHelpers

/-- Every root `b : L` of `minpoly E a` is a `q^(2k)`-power Frobenius conjugate of `a` for some
`k < [L : E]`. -/
theorem eq_pow_of_minpoly_root {E L : Type*} [Field E] [Finite E] [StarRing E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [Field L] [Finite L] [Algebra E L]
    {a b : L} (hroot : Polynomial.aeval b (minpoly E a) = 0) :
    ∃ k : ℕ, k < Module.finrank E L ∧
      b = a ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * k)) := by
  set n := Module.finrank E L; set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  let f (k : ℕ) : Polynomial L := Polynomial.X - Polynomial.C (a ^ (q ^ (2 * k)))
  let P : Polynomial L := ∏ k ∈ Finset.range n, f k
  have hf_n : f n = f 0 := by
    simp only [f, mul_zero, pow_zero, pow_one,
      show q ^ (2 * n) = Nat.card L from (natCard_L_eq E L).symm]
    let _ := Fintype.ofFinite L; rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hP_fix : P.map (qSqFrobAlgEquiv E L).toRingEquiv.toRingHom = P := by
    rw [Polynomial.map_prod]
    have hmap (k : ℕ) : (f k).map (qSqFrobAlgEquiv E L).toRingEquiv.toRingHom = f (k + 1) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change Polynomial.X - Polynomial.C (qSqFrobAlgEquiv E L (a ^ (q ^ (2 * k)))) = _
      rw [qSqFrobAlgEquiv_apply, ← pow_mul, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring]
    simp_rw [hmap]
    refine mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (a ^ (q ^ (2 * 0)))) ?_
    rw [← Finset.prod_range_succ', Finset.prod_range_succ, hf_n]
  have hbot : IntermediateField.frobeniusPow E L 1 = ⊥ :=
    le_antisymm (Submodule.eq_of_le_of_finrank_eq
      (show (⊥ : IntermediateField E L).toSubmodule ≤
        (IntermediateField.frobeniusPow E L 1).toSubmodule from fun x hx ↦ by
          obtain ⟨c, rfl⟩ := (IntermediateField.mem_bot (F := E) (E := L)).mp hx
          exact IntermediateField.algebraMap_mem _ c) (by
        change Module.finrank E (⊥ : IntermediateField E L) =
          Module.finrank E (IntermediateField.frobeniusPow E L 1)
        rw [IntermediateField.finrank_bot, IntermediateField.finrank_frobeniusPow,
          Nat.gcd_one_left])).ge bot_le
  have hcoeff (i : ℕ) : ∃ c : E, algebraMap E L c = P.coeff i := by
    have hmem : P.coeff i ∈ IntermediateField.frobeniusPow E L 1 := by
      rw [IntermediateField.mem_frobeniusPow, pow_one,
        FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)]
      have hc := congrArg (fun p : Polynomial L ↦ p.coeff i) hP_fix
      rw [Polynomial.coeff_map] at hc; exact (qSqFrobAlgEquiv_apply E L _).symm.trans hc
    rw [hbot, IntermediateField.mem_bot] at hmem; exact hmem
  classical
  let Q : Polynomial E := ∑ i ∈ P.support, Polynomial.monomial i (hcoeff i).choose
  have hQP : Q.map (algebraMap E L) = P := by
    simp only [Q, Polynomial.map_sum, Polynomial.map_monomial]
    conv_rhs => rw [P.as_sum_support]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hcoeff i).choose_spec]
  have hQa : Polynomial.aeval a Q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr Module.finrank_pos) (by simp [f])
  obtain ⟨R, hR⟩ := minpoly.dvd E a hQa
  have hPb : Polynomial.eval b P = 0 := by
    rw [← hQP, Polynomial.eval_map, ← Polynomial.aeval_def, hR, map_mul, hroot, zero_mul]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hPb
  obtain ⟨k, hk, hbk⟩ := hPb
  exact ⟨k, Finset.mem_range.mp hk, sub_eq_zero.mp (by simpa [f] using hbk)⟩

private lemma zpow_mod_orderOf {G : Type*} [Group G] (φ : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf φ = n) (k : ℤ) : ∃ r : Fin n, φ ^ k = φ ^ r.val := by
  have hmod_lt := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
  have hmod_nn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
  refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]
  refine eq_of_mul_inv_eq_one ?_
  rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg, ← orderOf_dvd_iff_zpow_eq_one, hord]
  exact ⟨k / (n : ℤ), by linarith [Int.mul_ediv_add_emod k (n : ℤ)]⟩

/-- Any element of `f.range ⊔ Subgroup.zpowers φ` where `φ` has finite order `n` and normalizes
`f.range` can be written as `f a * φ ^ r` with `r : Fin n`. -/
theorem semidirect_exists_rep {G A : Type*} [Group G] [Group A] (f : A →* G) (φ : G)
    {n : ℕ} (hn : 0 < n) (hord : orderOf φ = n) (hconj : ∀ a : A, ∃ b : A, φ * f a = f b * φ)
    {h : G} (hh : h ∈ f.range ⊔ Subgroup.zpowers φ) : ∃ p : A × Fin n, f p.1 * φ ^ p.2.val = h := by
  have hnorm_nat : ∀ (s : ℕ) (a : A), ∃ b : A, φ ^ s * f a = f b * φ ^ s := fun s ↦ by
    induction s with
    | zero => intro a; exact ⟨a, by simp⟩
    | succ s ih =>
      intro a; obtain ⟨b, hb⟩ := ih a; obtain ⟨c, hc⟩ := hconj b
      exact ⟨c, by rw [pow_succ', mul_assoc, hb, ← mul_assoc, hc, mul_assoc, ← pow_succ']⟩
  have hnorm (k : ℤ) (a : A) : ∃ b : A, φ ^ k * f a = f b * φ ^ k := by
    obtain ⟨r, hr⟩ := zpow_mod_orderOf φ hn hord k; rw [hr]; exact hnorm_nat r.val a
  let S : Subgroup G :=
    { carrier := {x | ∃ (a : A) (k : ℤ), f a * φ ^ k = x}
      one_mem' := ⟨1, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, k₁, rfl⟩ ⟨b, k₂, rfl⟩; obtain ⟨b', hb'⟩ := hnorm k₁ b
        exact ⟨a * b', k₁ + k₂, by
          rw [map_mul, zpow_add, mul_assoc, ← mul_assoc (f b'), ← hb']; group⟩
      inv_mem' := by
        rintro _ ⟨a, k, rfl⟩; obtain ⟨b, hb⟩ := hnorm (-k) a⁻¹
        exact ⟨b, -k, by rw [← hb, map_inv, mul_inv_rev, zpow_neg]⟩ }
  obtain ⟨a, k, rfl⟩ := (sup_le (by rintro _ ⟨a, rfl⟩; exact ⟨a, 0, by simp⟩)
    (by rintro _ ⟨k, rfl⟩; exact ⟨1, k, by simp⟩) : f.range ⊔ Subgroup.zpowers φ ≤ S) hh
  obtain ⟨r, hr⟩ := zpow_mod_orderOf φ hn hord k; exact ⟨(a, r), by rw [hr]⟩

/-- If every element of `H = f.range ⊔ Subgroup.zpowers φ` has a unique representation
`f a * φ ^ r` (`a : A`, `r : Fin n`), then `Nat.card H = n * Nat.card A`. -/
theorem semidirect_card {G A : Type*} [Group G] [Group A] (f : A →* G) (φ : G) {n : ℕ}
    {H : Subgroup G} (hH : H = f.range ⊔ Subgroup.zpowers φ)
    (hrep : ∀ h ∈ H, ∃! p : A × Fin n, f p.1 * φ ^ p.2.val = h) :
    Nat.card H = n * Nat.card A := by
  have hmem (p : A × Fin n) : f p.1 * φ ^ p.2.val ∈ H := hH ▸ Subgroup.mul_mem _
    (Subgroup.mem_sup_left ⟨p.1, rfl⟩) (Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ _))
  let e : A × Fin n ≃ H := Equiv.ofBijective (fun p ↦ ⟨f p.1 * φ ^ p.2.val, hmem p⟩)
    ⟨fun p₁ p₂ h ↦ (hrep _ (hmem p₂)).unique (y₁ := p₁) (y₂ := p₂) (congrArg Subtype.val h) rfl,
     fun ⟨h, hh⟩ ↦ let ⟨p, hp, _⟩ := hrep h hh; ⟨p, Subtype.ext hp⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin, mul_comm]

/-- Divisibility constraint on the Singer-cycle exponent `t` for a prime-order element in a
semidirect normalizer with cyclic base generated by `η` of order `|q₀ ^ n - 1|`. -/
theorem prime_order_exponent_dvd {G : Type*} [Group G] {η : G} {q₀ t : ℤ}
    {n j r c : ℕ} (hr : r.Prime) (hrn : r ∣ n) (hj : j < n) (hnjr : n ∣ j * r)
    (hcop_c : Nat.Coprime c r) (hΦ : ∑ k ∈ Finset.range r, (q₀ ^ (n / r)) ^ k ≠ 0)
    (hord : orderOf η = (q₀ ^ n - 1).natAbs)
    (hpow : (η ^ t) ^ (∑ k ∈ Finset.range r, q₀ ^ (c * j * k)) = 1) :
    ∃ j₁ : ℤ, t = j₁ * (q₀ ^ (n / r) - 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [mul_zero, zero_mul, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← zpow_mul] at hpow
    have hdvd_N : (q₀ ^ n - 1) ∣ t * (r : ℤ) :=
      Int.natAbs_dvd.mp (hord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hpow)
    set a : ℤ := q₀ ^ (n / r); set S : ℤ := ∑ k ∈ Finset.range r, a ^ k
    rw [show q₀ ^ n - 1 = (a - 1) * S by
      rw [mul_comm, geom_sum_mul, ← pow_mul, Nat.div_mul_cancel hrn]] at hdvd_N
    by_cases hrA : (r : ℤ) ∣ a - 1
    · have hrS : (r : ℤ) ∣ S := (dvd_sub_left (dvd_refl (r : ℤ))).mp <| hrA.trans <| by
        rw [show S - (r : ℤ) = ∑ k ∈ Finset.range r, (a ^ k - 1) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]]
        exact Finset.dvd_sum fun k _ ↦ by simpa using sub_dvd_pow_sub_pow a 1 k
      obtain ⟨S', hS'⟩ := hrS
      rw [hS', show (a - 1) * ((r : ℤ) * S') = ((a - 1) * S') * (r : ℤ) by ring,
        mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hr.ne_zero)] at hdvd_N
      obtain ⟨j₁, hj₁⟩ := (dvd_mul_right (a - 1) S').trans hdvd_N; exact ⟨j₁, by linarith⟩
    · have hcop : IsCoprime (a - 1) (r : ℤ) :=
        ((Nat.prime_iff_prime_int.mp hr).coprime_iff_not_dvd.mpr hrA).symm
      obtain ⟨j₁, hj₁⟩ := hcop.dvd_of_dvd_mul_right ((dvd_mul_right (a - 1) S).trans hdvd_N)
      exact ⟨j₁, by linarith⟩
  · obtain ⟨j₂, hj₂⟩ : (n / r) ∣ j := by
      rw [show n = (n / r) * r from (Nat.div_mul_cancel hrn).symm] at hnjr
      exact Nat.dvd_of_mul_dvd_mul_right hr.pos hnjr
    have hj₂_pos : 0 < j₂ :=
      Nat.pos_of_ne_zero fun h0 ↦ hj0 (by rw [h0, mul_zero] at hj₂; exact hj₂)
    have hj₂_lt : j₂ < r := by
      by_contra hge; push Not at hge
      have := calc n = n / r * r := (Nat.div_mul_cancel hrn).symm
        _ ≤ n / r * j₂ := Nat.mul_le_mul_left _ hge
      omega
    have hcop : Nat.Coprime (c * j₂) r :=
      hcop_c.mul_left (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj₂_pos hj₂_lt)).symm
    have hrew (k : ℕ) : c * j * k = n * (c * j₂) * k / r := by
      rw [hj₂, show n * (c * j₂) * k = r * (c * (n / r * j₂) * k) by
        calc n * (c * j₂) * k = (n / r * r) * (c * j₂) * k := by rw [Nat.div_mul_cancel hrn]
          _ = r * (c * (n / r * j₂) * k) := by ring, Nat.mul_div_right _ hr.pos]
    simp_rw [hrew] at hpow
    obtain ⟨j₁, hj₁, _⟩ := PaperLib.SemilinearGroup.exists_zpow_eq_of_zpow_geom_sum_eq_one
      hrn hcop hΦ hord hpow
    exact ⟨j₁, hj₁⟩

/-- Coprime-order conjugacy intersection bound in a semidirect product `H = f.range ⋊ ⟨φ⟩` when
fusion of `y ∈ f.range` inside `f.range` is controlled by `H`. -/
theorem semidirect_natCard_isConj_inter_le {G A : Type*} [Group G] [CommGroup A]
    (f : A →* G) (φ : G) {n r : ℕ} [NeZero n] {H : Subgroup G}
    (hH : H = f.range ⊔ Subgroup.zpowers φ) (hord : orderOf φ = n) (hr : r.Prime)
    (hrn : ¬ r ∣ n) (hconj : ∀ (s : ℕ) (a : A), ∃ b : A, φ ^ s * f a = f b * φ ^ s)
    (hrep : ∀ h ∈ H, ∃! p : A × Fin n, f p.1 * φ ^ p.2.val = h)
    {y : G} (hy : y ∈ f.range) (hy_ord : orderOf y = r)
    (hfus : ∀ x ∈ f.range, IsConj y x → ∃ h ∈ H, h * y * h⁻¹ = x) :
    Nat.card {x : G | x ∈ (H : Set G) ∧ IsConj y x} ≤ n := by
  have hn : 0 < n := NeZero.pos n
  let proj : H →* Multiplicative (ZMod n) :=
    { toFun := fun h ↦ Multiplicative.ofAdd ((hrep h.val h.property).choose.2.val : ZMod n)
      map_one' := by
        have h1 : (hrep 1 H.one_mem).choose = (1, ⟨0, hn⟩) :=
          (hrep 1 H.one_mem).unique (hrep 1 H.one_mem).choose_spec.1 (y₂ := (1, ⟨0, hn⟩)) (by simp)
        change Multiplicative.ofAdd ((hrep 1 H.one_mem).choose.2.val : ZMod n) = 1
        rw [h1]; simp
      map_mul' := fun h₁ h₂ ↦ by
        set p₁ := (hrep h₁.val h₁.property).choose; set p₂ := (hrep h₂.val h₂.property).choose
        have hp₁ : f p₁.1 * φ ^ p₁.2.val = h₁.val := (hrep h₁.val h₁.property).choose_spec.1
        have hp₂ : f p₂.1 * φ ^ p₂.2.val = h₂.val := (hrep h₂.val h₂.property).choose_spec.1
        obtain ⟨b, hb⟩ := hconj p₁.2.val p₂.1
        have hφn : φ ^ n = 1 := hord ▸ pow_orderOf_eq_one φ
        have hmod : φ ^ (p₁.2.val + p₂.2.val) = φ ^ ((p₁.2.val + p₂.2.val) % n) := by
          conv_lhs => rw [← Nat.div_add_mod (p₁.2.val + p₂.2.val) n]
          rw [pow_add, pow_mul, hφn, one_pow, one_mul]
        have hprod : f (p₁.1 * b) * φ ^ (⟨(p₁.2.val + p₂.2.val) % n, Nat.mod_lt _ hn⟩ : Fin n).val =
            (h₁ * h₂).val := by
          change f (p₁.1 * b) * φ ^ ((p₁.2.val + p₂.2.val) % n) = h₁.val * h₂.val
          rw [map_mul, ← hmod, pow_add, mul_assoc, ← mul_assoc (f b), ← hb, mul_assoc
              (φ ^ p₁.2.val),
            hp₂, ← mul_assoc, hp₁]
        have hu : (hrep (h₁ * h₂).val (h₁ * h₂).property).choose =
            (p₁.1 * b, ⟨(p₁.2.val + p₂.2.val) % n, Nat.mod_lt _ hn⟩) :=
          (hrep (h₁ * h₂).val (h₁ * h₂).property).unique
            (hrep (h₁ * h₂).val (h₁ * h₂).property).choose_spec.1 hprod
        rw [hu]
        change Multiplicative.ofAdd (((p₁.2.val + p₂.2.val) % n : ℕ) : ZMod n) =
          Multiplicative.ofAdd (p₁.2.val : ZMod n) * Multiplicative.ofAdd (p₂.2.val : ZMod n)
        rw [← ofAdd_add, ZMod.natCast_mod, Nat.cast_add] }
  have hker : ∀ h : H, h ∈ proj.ker → (h : G) ∈ f.range := fun h hh ↦ by
    set p := (hrep h.val h.property).choose
    have hp : f p.1 * φ ^ p.2.val = h.val := (hrep h.val h.property).choose_spec.1
    have hh' : Multiplicative.ofAdd (p.2.val : ZMod n) = Multiplicative.ofAdd (0 : ZMod n) := hh
    have hp2 : p.2.val = 0 := Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff p.2.val n).mp (Multiplicative.ofAdd.injective hh')) p.2.isLt
    rw [hp2, pow_zero, mul_one] at hp; exact ⟨p.1, hp⟩
  have hcomm : ∀ s ∈ f.range, s * y = y * s := by
    rintro _ ⟨a, rfl⟩; obtain ⟨b, rfl⟩ := hy; rw [← map_mul, ← map_mul, mul_comm]
  have hcardC : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (PaperLib.SemilinearGroup.natCard_isConj_inter_le_of_coprime_orderOf proj hker
    (hH ▸ Subgroup.mem_sup_left hy) hcomm
    (by rw [hy_ord, hcardC]; exact hr.coprime_iff_not_dvd.mpr hrn) hfus).trans_eq hcardC

end SemidirectHelpers

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness on `𝔽₄ = GaloisField 2 2` with Frobenius `star x = x ^ 2`: the scalar
center of `GU₂(2)` has order `3`. -/
theorem unitary_galoisField_two_two_witness :
    ∃ (inst : StarRing (GaloisField 2 2))
      (_ : FiniteField.IsQuadraticInvolution (@starRingEnd (GaloisField 2 2) _ inst)),
      @Nat.card (@unitaryScalarSubgroup 2 (GaloisField 2 2) _ inst) = 3 := by
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hinv : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two
  let instStar : StarRing (GaloisField 2 2) :=
    { star := σ, star_involutive := hinv.involutive
      star_mul := fun x y ↦ by rw [mul_comm, map_mul]
      star_add := fun x y ↦ map_add σ x y }
  have hσ : starRingEnd (GaloisField 2 2) = σ := RingHom.ext fun _ ↦ rfl
  have : FiniteField.IsQuadraticInvolution (starRingEnd (GaloisField 2 2)) := hσ ▸ hinv
  have hq : Nat.card ((starRingEnd (GaloisField 2 2)).eqLocusField (RingHom.id _)) = 2 := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
      (σ := starRingEnd (GaloisField 2 2))
    rw [GaloisField.card 2 2 two_ne_zero] at hsq
    nlinarith
  exact ⟨instStar, inferInstance, by rw [natCard_unitaryScalarSubgroup (by omega), hq]⟩

end SingerCycle
