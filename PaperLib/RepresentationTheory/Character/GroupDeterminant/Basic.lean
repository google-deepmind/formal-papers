module

public import Mathlib.LinearAlgebra.Determinant

import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank

/-!
# Group Matrix, Group Determinant, Integer Image, and Prime-Square Classification

This module develops the foundational theory of the group matrix and group determinant of a finite
group `G` over a commutative ring `R`, its realization via the left regular representation on the
group algebra `MonoidAlgebra R G`, the multiplicative closure properties of the integral group
determinant image `PaperLib.Group.intGroupDetImage G ⊆ ℤ`, and the classification of groups of
order `p ^ 2`.

## Main definitions

* `PaperLib.Group.groupMatrix`: the `G × G` group matrix `(g, h) ↦ a (g * h⁻¹)` associated to
  `a : G → R`.
* `PaperLib.Group.groupDet`: the group determinant `(groupMatrix a).det` without a `[DecidableEq G]`
  typeclass binder.
* `PaperLib.MonoidAlgebra.groupDet`: the group determinant of `x : MonoidAlgebra R G`.
* `PaperLib.Group.intGroupDetImage`: the set `Set.range (PaperLib.Group.groupDet (G := G) (R := ℤ))`
  of integral group determinant values.

## Main results

* `PaperLib.Group.groupMatrix_toMatrix_mulLeft`, `PaperLib.Group.groupMatrix_mul_groupMatrix`,
  `PaperLib.Group.groupMatrix_pow`, and `PaperLib.Group.trace_groupMatrix`: identification with the
  matrix of `LinearMap.mulLeft R x` in `MonoidAlgebra.basis G R`, multiplicativity, powers, and
  trace.
* `PaperLib.Group.groupDet_eq_det`, `PaperLib.Group.groupDet_eq_det_mulLeft`,
  `PaperLib.Group.groupDet_congr`, and `PaperLib.Group.sum_dvd_groupDet`: left-regular determinant
  formula, isomorphism invariance, and augmentation divisibility.
* `PaperLib.MonoidAlgebra.groupDet_one`, `PaperLib.MonoidAlgebra.groupDet_mul`,
  `PaperLib.MonoidAlgebra.groupDet_pow`, `PaperLib.MonoidAlgebra.groupDet_single_one`,
  `PaperLib.MonoidAlgebra.groupDet_single_pow_orderOf`, and `PaperLib.MonoidAlgebra.groupDet_map`:
  multiplicativity and ring-homomorphism properties on `MonoidAlgebra R G`.
* `PaperLib.Group.mul_mem_intGroupDetImage`, `PaperLib.Group.pow_mem_intGroupDetImage`,
  `PaperLib.Group.neg_mem_intGroupDetImage_of_odd_card`, and
  `PaperLib.Group.intGroupDetImage_congr`: closure and invariance properties of
  `PaperLib.Group.intGroupDetImage`.
* `PaperLib.Group.isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq`: every group of order
  `p ^ 2` (`p` prime) is commutative and isomorphic either to `Multiplicative (ZMod (p ^ 2))` or to
  `Multiplicative (ZMod p) × Multiplicative (ZMod p)`.

## References

* K. W. Johnson, *Group Matrices, Group Determinants and Representation Theory*, Springer, 2019,
  DOI: `10.1007/978-3-030-28300-1`.
* J.-P. Serre, *Linear Representations of Finite Groups*, Grad. Texts in Math. **42**,
  Springer-Verlag, 1977, DOI: `10.1007/978-1-4684-9458-7`.
* Chatchawan Panraksa, *The $5$-divisible integer group determinants for the elementary abelian
  group of order 25*, arXiv:2608.04267 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Group

section GroupMatrix

variable {G R : Type*} [Group G]

/-- The group matrix of a function `a : G → R`, whose `(g, h)`-entry is `a (g * h⁻¹)`. -/
@[expose] def groupMatrix (a : G → R) : Matrix G G R :=
  Matrix.of fun g h ↦ a (g * h⁻¹)

/-- Definitional characterization of `PaperLib.Group.groupMatrix`. -/
theorem groupMatrix_def (a : G → R) :
    groupMatrix a = Matrix.of fun g h ↦ a (g * h⁻¹) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Group.groupMatrix`. -/
@[simp, grind =]
theorem groupMatrix_apply (a : G → R) (g h : G) :
    groupMatrix a g h = a (g * h⁻¹) := by
  rfl

/-- The group matrix of the indicator of `1 : G` is the identity matrix. -/
theorem groupMatrix_one [Zero R] [One R] [DecidableEq G] :
    groupMatrix (fun g : G ↦ if g = 1 then (1 : R) else 0) = 1 := by
  ext g h
  simp [Matrix.one_apply, mul_inv_eq_one]

/-- The group matrix of the zero function is the zero matrix. -/
@[simp]
theorem groupMatrix_zero [Zero R] : groupMatrix (0 : G → R) = 0 := by
  rfl

/-- `PaperLib.Group.groupMatrix` preserves pointwise addition. -/
@[simp]
theorem groupMatrix_add [Add R] (a b : G → R) :
    groupMatrix (a + b) = groupMatrix a + groupMatrix b := by
  rfl

/-- `PaperLib.Group.groupMatrix` preserves pointwise subtraction. -/
@[simp]
theorem groupMatrix_sub [Sub R] (a b : G → R) :
    groupMatrix (a - b) = groupMatrix a - groupMatrix b := by
  rfl

/-- `PaperLib.Group.groupMatrix` preserves pointwise negation. -/
@[simp]
theorem groupMatrix_neg [Neg R] (a : G → R) :
    groupMatrix (-a) = -groupMatrix a := by
  rfl

/-- `PaperLib.Group.groupMatrix` preserves pointwise scalar multiplication. -/
@[simp]
theorem groupMatrix_smul {α : Type*} [SMul α R] (c : α) (a : G → R) :
    groupMatrix (c • a) = c • groupMatrix a := by
  rfl

/-- Mapping a function entrywise across a group matrix equals the group matrix of the composed
function. -/
theorem groupMatrix_map {S : Type*} (f : R → S) (a : G → R) :
    (groupMatrix a).map f = groupMatrix (fun g ↦ f (a g)) := by
  rfl

/-- With respect to the standard basis `MonoidAlgebra.basis G R`, the matrix of left multiplication
by `x : MonoidAlgebra R G` equals `PaperLib.Group.groupMatrix (fun g ↦ x.coeff g)`. -/
theorem groupMatrix_toMatrix_mulLeft [Fintype G] [DecidableEq G] [CommSemiring R]
    (x : MonoidAlgebra R G) :
    LinearMap.toMatrix (MonoidAlgebra.basis G R) (MonoidAlgebra.basis G R)
        (LinearMap.mulLeft R x) =
      groupMatrix (fun g ↦ x.coeff g) := by
  ext g h
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, MonoidAlgebra.basis_apply,
    groupMatrix_apply]
  change (x * MonoidAlgebra.single h 1).coeff g = x.coeff (g * h⁻¹)
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]

/-- Multiplication of group matrices corresponds to convolution in the group algebra
`MonoidAlgebra R G`. -/
theorem groupMatrix_mul_groupMatrix [Fintype G] [Semiring R] (x y : MonoidAlgebra R G) :
    groupMatrix (fun g ↦ x.coeff g) * groupMatrix (fun g ↦ y.coeff g) =
      groupMatrix (fun g ↦ (x * y).coeff g) := by
  ext g h
  rw [Matrix.mul_apply, groupMatrix_apply, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simpa [groupMatrix_apply, mul_assoc] using
    ((Equiv.inv G).trans (Equiv.mulLeft g)).sum_comp
      (fun k ↦ x.coeff k * y.coeff (k⁻¹ * (g * h⁻¹)))

/-- Powers of the group matrix of `x : MonoidAlgebra R G` correspond to powers `x ^ k` in the
group algebra. -/
theorem groupMatrix_pow [Fintype G] [DecidableEq G] [Semiring R] (x : MonoidAlgebra R G) (k : ℕ) :
    groupMatrix (fun g ↦ x.coeff g) ^ k = groupMatrix (fun g ↦ (x ^ k).coeff g) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ← groupMatrix_one (G := G) (R := R)]
    ext g h
    simp [MonoidAlgebra.one_def, Finsupp.single_apply]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, groupMatrix_mul_groupMatrix]

/-- The trace of `PaperLib.Group.groupMatrix a` equals `Fintype.card G • a 1`. -/
theorem trace_groupMatrix [Fintype G] [AddCommMonoid R] (a : G → R) :
    (groupMatrix a).trace = Fintype.card G • a 1 := by
  simp [Matrix.trace]

end GroupMatrix

section GroupDet

variable {G R : Type*} [Group G] [Fintype G] [CommRing R]

/-- The group determinant of a function `a : G → R`, defined as the determinant of
`PaperLib.Group.groupMatrix a` without requiring a `[DecidableEq G]` instance in the signature. -/
noncomputable def groupDet (a : G → R) : R :=
  by classical exact (groupMatrix a).det

/-- Definitional expansion of `PaperLib.Group.groupDet`. -/
theorem groupDet_def (a : G → R) :
    groupDet a = by classical exact (groupMatrix a).det := by
  rfl

/-- For any `[DecidableEq G]` instance, `PaperLib.Group.groupDet a` agrees with
`(PaperLib.Group.groupMatrix a).det`. -/
theorem groupDet_eq_det [DecidableEq G] (a : G → R) :
    groupDet a = (groupMatrix a).det := by
  rw [groupDet_def]
  convert rfl

/-- The group determinant of `x : MonoidAlgebra R G` equals the endomorphism determinant
`(LinearMap.mulLeft R x).det`. -/
theorem groupDet_eq_det_mulLeft (x : MonoidAlgebra R G) :
    groupDet (fun g ↦ x.coeff g) = (LinearMap.mulLeft R x).det := by
  classical
  rw [groupDet_eq_det, ← groupMatrix_toMatrix_mulLeft, LinearMap.det_toMatrix]

/-- The group determinant of the indicator of `1 : G` is `1`. -/
theorem groupDet_one [DecidableEq G] :
    groupDet (fun g : G ↦ if g = 1 then (1 : R) else 0) = 1 := by
  rw [groupDet_eq_det, groupMatrix_one, Matrix.det_one]

/-- The group determinant of the zero function is `0`. -/
theorem groupDet_zero : groupDet (0 : G → R) = 0 := by
  classical
  rw [groupDet_eq_det, groupMatrix_zero, Matrix.det_zero]

/-- Scaling `a : G → R` by `c : R` scales `PaperLib.Group.groupDet a` by `c ^ Fintype.card G`. -/
theorem groupDet_smul (c : R) (a : G → R) :
    groupDet (c • a) = c ^ Fintype.card G * groupDet a := by
  classical
  rw [groupDet_eq_det, groupMatrix_smul, Matrix.det_smul, groupDet_eq_det]

/-- Negating `a : G → R` multiplies `PaperLib.Group.groupDet a` by `(-1) ^ Fintype.card G`. -/
theorem groupDet_neg (a : G → R) :
    groupDet (-a) = (-1) ^ Fintype.card G * groupDet a := by
  classical
  rw [groupDet_eq_det, groupMatrix_neg, Matrix.det_neg, groupDet_eq_det]

/-- Ring homomorphisms commute with `PaperLib.Group.groupDet`. -/
theorem groupDet_map {S : Type*} [CommRing S] (f : R →+* S) (a : G → R) :
    groupDet (fun g ↦ f (a g)) = f (groupDet a) := by
  classical
  rw [groupDet_eq_det, groupDet_eq_det, RingHom.map_det, RingHom.mapMatrix_apply, groupMatrix_map]

/-- Group isomorphisms preserve `PaperLib.Group.groupDet`. -/
theorem groupDet_congr {H : Type*} [Group H] [Fintype H] (e : G ≃* H) (a : G → R) :
    groupDet (fun h ↦ a (e.symm h)) = groupDet a := by
  classical
  rw [groupDet_eq_det, groupDet_eq_det]
  have hmat : groupMatrix (fun h ↦ a (e.symm h)) =
      (groupMatrix a).submatrix e.symm.toEquiv e.symm.toEquiv := by
    ext h₁ h₂
    simp [map_mul, map_inv]
  rw [hmat, Matrix.det_submatrix_equiv_self]

/-- The augmentation sum `∑ g : G, a g` divides `PaperLib.Group.groupDet a`. -/
theorem sum_dvd_groupDet (a : G → R) : ∑ g : G, a g ∣ groupDet a := by
  classical
  rw [groupDet_eq_det]
  let M : Matrix G G R := groupMatrix a
  have hdet : M.det = (M.updateRow 1 (∑ k : G, M k)).det := by
    simpa using (Matrix.det_updateRow_sum M 1 (fun _ ↦ (1 : R))).symm
  have hrow (h : G) : (∑ k : G, M k) h = ∑ g : G, a g := by
    have hsum : (∑ k : G, M k) = ∑ k : G, fun j ↦ M k j := rfl
    rw [hsum, Finset.sum_apply]
    simp only [M, groupMatrix_apply]
    exact Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun _ ↦ rfl
  rw [hdet, Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (M.updateRow 1 (∑ k : G, M k)) (σ i) i) (Finset.mem_univ (σ⁻¹ 1))]
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Matrix.updateRow_self, hrow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dvd_rfl _) _

end GroupDet

end PaperLib.Group

namespace PaperLib.MonoidAlgebra

variable {G R : Type*} [Group G] [Fintype G] [CommRing R]

/-- The group determinant of an element `x : MonoidAlgebra R G`, defined as the group determinant
of its coefficient function `fun g ↦ x.coeff g`. -/
noncomputable def groupDet (x : MonoidAlgebra R G) : R :=
  PaperLib.Group.groupDet (fun g ↦ x.coeff g)

/-- Definitional expansion of `PaperLib.MonoidAlgebra.groupDet`. -/
theorem groupDet_def (x : MonoidAlgebra R G) :
    groupDet x = PaperLib.Group.groupDet (fun g ↦ x.coeff g) := by
  rfl

/-- `PaperLib.MonoidAlgebra.groupDet x` equals the determinant of left multiplication by `x`. -/
theorem groupDet_eq_det_mulLeft (x : MonoidAlgebra R G) :
    groupDet x = (LinearMap.mulLeft R x).det := by
  exact PaperLib.Group.groupDet_eq_det_mulLeft x

/-- The group determinant of `1 : MonoidAlgebra R G` is `1`. -/
@[simp]
theorem groupDet_one : groupDet (1 : MonoidAlgebra R G) = 1 := by
  rw [groupDet_eq_det_mulLeft]
  have hid : LinearMap.mulLeft R (1 : MonoidAlgebra R G) = LinearMap.id := by
    ext y
    simp
  rw [hid, LinearMap.det_id]

/-- The group determinant of `0 : MonoidAlgebra R G` is `0`. -/
theorem groupDet_zero : groupDet (0 : MonoidAlgebra R G) = 0 := by
  exact PaperLib.Group.groupDet_zero

/-- The group determinant of `x * y` in `MonoidAlgebra R G` is `groupDet x * groupDet y`. -/
@[simp]
theorem groupDet_mul (x y : MonoidAlgebra R G) :
    groupDet (x * y) = groupDet x * groupDet y := by
  classical
  rw [groupDet_def, PaperLib.Group.groupDet_eq_det, ← PaperLib.Group.groupMatrix_mul_groupMatrix,
    Matrix.det_mul, ← PaperLib.Group.groupDet_eq_det, ← PaperLib.Group.groupDet_eq_det]
  rfl

/-- The group determinant of `x ^ k` in `MonoidAlgebra R G` is `groupDet x ^ k`. -/
@[simp]
theorem groupDet_pow (x : MonoidAlgebra R G) (k : ℕ) :
    groupDet (x ^ k) = groupDet x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, groupDet_mul, ih, pow_succ]

/-- Scaling `x : MonoidAlgebra R G` by `c : R` scales `groupDet x` by `c ^ Fintype.card G`. -/
theorem groupDet_smul (c : R) (x : MonoidAlgebra R G) :
    groupDet (c • x) = c ^ Fintype.card G * groupDet x := by
  exact PaperLib.Group.groupDet_smul c (fun g ↦ x.coeff g)

/-- Negating `x : MonoidAlgebra R G` multiplies `groupDet x` by `(-1) ^ Fintype.card G`. -/
theorem groupDet_neg (x : MonoidAlgebra R G) :
    groupDet (-x) = (-1) ^ Fintype.card G * groupDet x := by
  exact PaperLib.Group.groupDet_neg (fun g ↦ x.coeff g)

/-- The group determinant of the scalar element `single 1 r` is `r ^ Fintype.card G`. -/
theorem groupDet_single_one (r : R) :
    groupDet (MonoidAlgebra.single (1 : G) r) = r ^ Fintype.card G := by
  have hs : MonoidAlgebra.single (1 : G) r = r • (1 : MonoidAlgebra R G) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, groupDet_smul, groupDet_one, mul_one]

/-- Raising the group determinant of a group basis element `single g 1` to `orderOf g` yields
`1`. -/
theorem groupDet_single_pow_orderOf (g : G) :
    groupDet (MonoidAlgebra.single g (1 : R)) ^ orderOf g = 1 := by
  rw [← groupDet_pow, MonoidAlgebra.single_pow, pow_orderOf_eq_one, one_pow,
    ← MonoidAlgebra.one_def, groupDet_one]

/-- Coefficientwise ring homomorphisms commute with `PaperLib.MonoidAlgebra.groupDet`. -/
theorem groupDet_map {S : Type*} [CommRing S] (f : R →+* S) (x : MonoidAlgebra R G) :
    groupDet (MonoidAlgebra.mapRingHom G f x) = f (groupDet x) := by
  simpa [groupDet_def] using PaperLib.Group.groupDet_map f (fun g ↦ x.coeff g)

end PaperLib.MonoidAlgebra

namespace PaperLib.Group

section IntGroupDetImage

/-- The set of integer values attained by the integral group determinant of a finite group `G`. -/
noncomputable def intGroupDetImage (G : Type*) [Group G] [Fintype G] : Set ℤ :=
  Set.range (groupDet (G := G) (R := ℤ))

variable {G : Type*} [Group G] [Fintype G]

/-- Definitional expansion of `PaperLib.Group.intGroupDetImage`. -/
theorem intGroupDetImage_def :
    intGroupDetImage G = Set.range (groupDet (G := G) (R := ℤ)) := by
  rfl

/-- An integer `d` lies in `PaperLib.Group.intGroupDetImage G` iff it is `groupDet a` for some
`a : G → ℤ`. -/
@[grind =]
theorem mem_intGroupDetImage_iff (d : ℤ) :
    d ∈ intGroupDetImage G ↔ ∃ a : G → ℤ, groupDet a = d := by
  rfl

/-- An integer `d` lies in `PaperLib.Group.intGroupDetImage G` iff it is `groupDet x` for some
`x : MonoidAlgebra ℤ G`. -/
theorem mem_intGroupDetImage_iff_monoidAlgebra (d : ℤ) :
    d ∈ intGroupDetImage G ↔ ∃ x : MonoidAlgebra ℤ G, PaperLib.MonoidAlgebra.groupDet x = d := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm a), ?_⟩
    rfl
  · rintro ⟨x, rfl⟩
    exact ⟨fun g ↦ x.coeff g, rfl⟩

/-- `1` always belongs to `PaperLib.Group.intGroupDetImage G`. -/
theorem one_mem_intGroupDetImage : (1 : ℤ) ∈ intGroupDetImage G :=
  (mem_intGroupDetImage_iff_monoidAlgebra 1).mpr ⟨1, PaperLib.MonoidAlgebra.groupDet_one⟩

/-- `0` always belongs to `PaperLib.Group.intGroupDetImage G`. -/
theorem zero_mem_intGroupDetImage : (0 : ℤ) ∈ intGroupDetImage G := by
  exact ⟨0, groupDet_zero⟩

/-- `PaperLib.Group.intGroupDetImage G` is closed under multiplication. -/
theorem mul_mem_intGroupDetImage {d₁ d₂ : ℤ} (h₁ : d₁ ∈ intGroupDetImage G)
    (h₂ : d₂ ∈ intGroupDetImage G) : d₁ * d₂ ∈ intGroupDetImage G := by
  obtain ⟨x₁, rfl⟩ := (mem_intGroupDetImage_iff_monoidAlgebra d₁).mp h₁
  obtain ⟨x₂, rfl⟩ := (mem_intGroupDetImage_iff_monoidAlgebra d₂).mp h₂
  exact (mem_intGroupDetImage_iff_monoidAlgebra _).mpr
    ⟨x₁ * x₂, PaperLib.MonoidAlgebra.groupDet_mul x₁ x₂⟩

/-- `PaperLib.Group.intGroupDetImage G` is closed under natural-number powers. -/
theorem pow_mem_intGroupDetImage {d : ℤ} (hd : d ∈ intGroupDetImage G) (k : ℕ) :
    d ^ k ∈ intGroupDetImage G := by
  obtain ⟨x, rfl⟩ := (mem_intGroupDetImage_iff_monoidAlgebra d).mp hd
  exact (mem_intGroupDetImage_iff_monoidAlgebra _).mpr
    ⟨x ^ k, PaperLib.MonoidAlgebra.groupDet_pow x k⟩

/-- When `Fintype.card G` is odd, `PaperLib.Group.intGroupDetImage G` is closed under negation. -/
theorem neg_mem_intGroupDetImage_of_odd_card (hodd : Odd (Fintype.card G)) {d : ℤ}
    (hd : d ∈ intGroupDetImage G) : -d ∈ intGroupDetImage G := by
  obtain ⟨a, rfl⟩ := hd
  refine ⟨-a, ?_⟩
  rw [groupDet_neg, hodd.neg_one_pow, neg_one_mul]

/-- Group isomorphisms preserve `PaperLib.Group.intGroupDetImage`. -/
theorem intGroupDetImage_congr {H : Type*} [Group H] [Fintype H] (e : G ≃* H) :
    intGroupDetImage G = intGroupDetImage H := by
  ext d
  simp only [mem_intGroupDetImage_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun h ↦ a (e.symm h), groupDet_congr e a⟩
  · rintro ⟨b, rfl⟩
    exact ⟨fun g ↦ b (e g), groupDet_congr e.symm b⟩

end IntGroupDetImage

section PrimeSquare

/-- Every group of order `p ^ 2` (`p` prime) is commutative and isomorphic either to the cyclic
group `Multiplicative (ZMod (p ^ 2))` or to the elementary abelian group
`Multiplicative (ZMod p) × Multiplicative (ZMod p)`. -/
theorem isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 2) :
    IsMulCommutative G ∧
      (Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
        Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hG
  refine ⟨hcomm, ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero 2 hp.ne_zero)
  by_cases hcyc : IsCyclic G
  · exact Or.inl ⟨(zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hG).toAddEquiv)⟩
  · have hpow_mul : ∀ g : G, g ^ p = 1 := by
      intro g
      obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ orderOf_dvd_natCard g)
      have hk_ne : k ≠ 2 := by
        intro hk2
        subst hk2
        exact hcyc (isCyclic_of_orderOf_eq_card g (hk.trans hG.symm))
      have hord_dvd : orderOf g ∣ p := by
        rw [hk]
        simpa using pow_dvd_pow p (show k ≤ 1 by omega)
      exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    let : CommGroup G := { ‹Group G› with mul_comm := hcomm.is_comm.comm }
    have hpow : ∀ x : Additive G, p ^ 1 • x = 0 := fun x ↦ by
      rw [pow_one]
      exact congrArg Additive.ofMul (hpow_mul x.toMul)
    have hcard : Nat.card (Additive G) = p ^ (2 * 1) := by
      simpa [Nat.card_congr Additive.toMul] using hG
    have htor : AddSubgroup.torsionBy (Additive G) (p : ℤ) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by simpa using hpow x)
    have hcardp : Nat.card (AddSubgroup.torsionBy (Additive G) (p : ℤ)) = p ^ 2 := by
      rw [htor, AddSubgroup.card_top]
      simpa [Nat.card_congr Additive.toMul] using hG
    obtain ⟨e⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_prod_zmod_primePow
      (G := Additive G) hp hpow hcard hcardp
    let e' : Additive G ≃+ ZMod p × ZMod p :=
      e.trans (AddEquiv.prodCongr (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
        (ZMod.ringEquivCongr (pow_one p)).toAddEquiv)
    exact Or.inr ⟨(AddEquiv.toMultiplicativeRight e').trans
      (MulEquiv.prodMultiplicative (ZMod p) (ZMod p))⟩

end PrimeSquare

section Witnesses

/-- Explicit formula for the group determinant of `Multiplicative (ZMod 2)` over any commutative
ring `R`. -/
theorem groupDet_multiplicative_zmod_two {R : Type*} [CommRing R]
    (a : Multiplicative (ZMod 2) → R) :
    groupDet a = a (.ofAdd 0) ^ 2 - a (.ofAdd 1) ^ 2 := by
  rw [groupDet_eq_det]
  let e : Fin 2 ≃ Multiplicative (ZMod 2) :=
    { toFun := fun i ↦ .ofAdd (i.val : ZMod 2)
      invFun := fun g ↦ ⟨g.toAdd.val, g.toAdd.val_lt⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun g ↦ Multiplicative.toAdd.injective (ZMod.natCast_zmod_val g.toAdd) }
  rw [← Matrix.det_submatrix_equiv_self e (groupMatrix a), Matrix.det_fin_two]
  have h00 : e 0 * (e 0)⁻¹ = .ofAdd 0 := by decide
  have h11 : e 1 * (e 1)⁻¹ = .ofAdd 0 := by decide
  have h01 : e 0 * (e 1)⁻¹ = .ofAdd 1 := by decide
  have h10 : e 1 * (e 0)⁻¹ = .ofAdd 1 := by decide
  simp only [Matrix.submatrix_apply, groupMatrix_apply, h00, h11, h01, h10, sq]

/-- The group determinant of any constant function on a nontrivial finite group vanishes. -/
theorem groupDet_const_of_nontrivial {G R : Type*} [Group G] [Fintype G] [Nontrivial G]
    [CommRing R] (c : R) :
    groupDet (fun _ : G ↦ c) = 0 := by
  classical
  obtain ⟨g, h, hne⟩ := exists_pair_ne G
  rw [groupDet_eq_det]
  exact Matrix.det_zero_of_row_eq hne rfl

/-- Non-vacuity witness on `Multiplicative (ZMod 5)`: the constant-`1` function has group
determinant `0`. -/
theorem groupDet_multiplicative_zmod_five_const_one {R : Type*} [CommRing R] :
    groupDet (fun _ : Multiplicative (ZMod 5) ↦ (1 : R)) = 0 := by
  have : Nontrivial (Multiplicative (ZMod 5)) := ⟨⟨1, .ofAdd 1, by decide⟩⟩
  exact groupDet_const_of_nontrivial 1

/-- Non-vacuity witness for the prime-square classification at `p = 5` on the non-cyclic group
`Multiplicative (ZMod 5) × Multiplicative (ZMod 5)` of order `25`. -/
private theorem exists_mulEquiv_twentyFive_witness :
    IsMulCommutative (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) ∧
      (Nonempty
          ((Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) ≃*
            Multiplicative (ZMod (5 ^ 2))) ∨
        Nonempty
          ((Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) ≃*
            Multiplicative (ZMod 5) × Multiplicative (ZMod 5))) ∧
      ¬ Nonempty
        ((Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) ≃*
          Multiplicative (ZMod (5 ^ 2))) := by
  have hcard : Nat.card (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) = 5 ^ 2 := by
    simp
  obtain ⟨hcomm, heq⟩ :=
    isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq (p := 5) Nat.prime_five hcard
  refine ⟨hcomm, heq, ?_⟩
  rintro ⟨e⟩
  have hcyc : IsCyclic (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) :=
    (MulEquiv.isCyclic e).mpr inferInstance
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 5)))
      (Nat.card (Multiplicative (ZMod 5))) :=
    (Group.isCyclic_prod_iff.mp hcyc).2.2
  simp at hcop

end Witnesses

end PaperLib.Group
