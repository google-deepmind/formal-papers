module

public import PaperLib.Algebra.Order.Positivstellensatz
public import TauCeti.Topology.Algebra.PointTopology.Basic

import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Ring.Semireal

/-!
# Real Character Loci and Archimedean Quadratic Modules on Commutative Real Algebras

This module develops the real character locus `AlgHom.realCharacterLocus` equipped with
`TauCeti.PointTopology`, bounded elements and Archimedean quadratic modules on arbitrary
commutative `ℝ`-algebras, the finite-type Putinar Positivstellensatz and Wörmann compactness
theorem, and the finitely-generated-subalgebra criterion for Archimedean preorderings.

## Main declarations

- `AlgHom.realCharacterLocus`, `AlgHom.isClosed_realCharacterLocus`,
  `AlgHom.realCharacterLocus_quadraticModuleClosure`,
  `AlgHom.realCharacterLocus_preorderingClosure`, `AlgHom.realCharacterLocus_comap_eq_preimage`,
  `AlgHom.realCharacterLocus_comap_of_surjective`,
  `AlgHom.realCharacterLocus_eq_preimage_basicClosedSet`,
  `AlgHom.image_mvPolynomialHomeomorph_realCharacterLocus`: real character loci in
  `TauCeti.PointTopology` and their bridge to `MvPolynomial.basicClosedSet`.
- `AddSubmonoid.IsBoundedIn`, `AddSubmonoid.isBoundedIn_iff_exists_sq_sub`,
  `AddSubmonoid.IsQuadraticModule.boundedSubalgebra`, `AddSubmonoid.IsArchimedeanOn`,
  `AddSubmonoid.isArchimedeanOn_iff_isArchimedeanQuadraticModule`,
  `AddSubmonoid.isArchimedeanOn_iff_forall_isBoundedIn`,
  `AddSubmonoid.isArchimedeanOn_iff_forall_sq_bounded`,
  `AddSubmonoid.isArchimedeanOn_iff_of_adjoin_eq_top`,
  `AddSubmonoid.isArchimedeanOn_iff_sum_sq_of_finset_adjoin_eq_top`,
  `AddSubmonoid.IsArchimedeanOn.isCompact_realCharacterLocus`,
  `AddSubmonoid.IsArchimedeanOn.comap`, `AddSubmonoid.IsArchimedeanOn.comap_subalgebra`,
  `AddSubmonoid.IsArchimedeanOn.map_of_surjective`: bounded subalgebras, Archimedean quadratic
  modules on general commutative `ℝ`-algebras, compactness of character loci, and functoriality.
- `AddSubmonoid.IsArchimedeanOn.mem_of_forall_eval_pos_of_finiteType`,
  `Subsemiring.isCompact_realCharacterLocus_iff_isArchimedeanOn_of_finiteType`,
  `Subsemiring.isArchimedeanOn_of_forall_fg_subalgebra`: finite-type Putinar Positivstellensatz,
  finite-type Wörmann compact-preordering theorem, and local-to-global Archimedean criterion via
  finitely generated subalgebras.
- `AddSubmonoid.isArchimedeanOn_quadraticModuleClosure_one_sub_X_sq`,
  `AddSubmonoid.not_isArchimedeanOn_sumSq_polynomial`: positive and negative witnesses on
  `Polynomial ℝ`.
-/

@[expose] public section

open Set Topology
open scoped TauCeti.PointTopology

namespace AlgHom

section Semiring

variable {A B : Type*} [Semiring A] [Algebra ℝ A] [Semiring B] [Algebra ℝ B]

/-- The *real character locus* `{α : A →ₐ[ℝ] ℝ | ∀ a ∈ S, 0 ≤ α a}` cut out by `S ⊆ A` inside the
space of `ℝ`-algebra characters equipped with `TauCeti.PointTopology`. -/
def realCharacterLocus (S : Set A) : Set (A →ₐ[ℝ] ℝ) :=
  {α : A →ₐ[ℝ] ℝ | ∀ a ∈ S, 0 ≤ α a}

/-- Explicit definitional formula for `AlgHom.realCharacterLocus`. -/
theorem realCharacterLocus_def (S : Set A) :
    realCharacterLocus S = {α : A →ₐ[ℝ] ℝ | ∀ a ∈ S, 0 ≤ α a} := rfl

/-- Membership characterization of `AlgHom.realCharacterLocus`. -/
@[simp, grind =] theorem mem_realCharacterLocus_iff {S : Set A} {α : A →ₐ[ℝ] ℝ} :
    α ∈ realCharacterLocus S ↔ ∀ a ∈ S, 0 ≤ α a := Iff.rfl

/-- Every real character locus is closed in `TauCeti.PointTopology`. -/
theorem isClosed_realCharacterLocus (S : Set A) : IsClosed (realCharacterLocus S) := by
  rw [show realCharacterLocus S = ⋂ a ∈ S, {α : A →ₐ[ℝ] ℝ | 0 ≤ α a} by ext; simp]
  exact isClosed_biInter fun a _ ↦
    isClosed_le continuous_const (TauCeti.PointTopology.continuous_eval a)

/-- `AlgHom.realCharacterLocus` reverses inclusions. -/
theorem realCharacterLocus_anti {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    realCharacterLocus S₂ ⊆ realCharacterLocus S₁ :=
  fun _ hα a ha ↦ hα a (h ha)

/-- The real character locus of the empty set is `Set.univ`. -/
@[simp] theorem realCharacterLocus_empty :
    realCharacterLocus (∅ : Set A) = Set.univ := by
  ext; simp

/-- The real character locus of a union is the intersection of the loci. -/
@[simp] theorem realCharacterLocus_union (S₁ S₂ : Set A) :
    realCharacterLocus (S₁ ∪ S₂) = realCharacterLocus S₁ ∩ realCharacterLocus S₂ := by
  ext; simp [or_imp, forall_and]

/-- The real character locus of an indexed union is the indexed intersection of the loci. -/
@[simp] theorem realCharacterLocus_iUnion {ι : Sort*} (S : ι → Set A) :
    realCharacterLocus (⋃ i, S i) = ⋂ i, realCharacterLocus (S i) := by
  ext α
  simp only [mem_realCharacterLocus_iff, mem_iUnion, forall_exists_index, mem_iInter]
  exact forall_comm

/-- The real character locus of the image `φ '' S` under `φ : B →ₐ[ℝ] A` is the preimage of
`realCharacterLocus S` under character precomposition `α ↦ α.comp φ`. -/
theorem realCharacterLocus_comap_eq_preimage (φ : B →ₐ[ℝ] A) (S : Set B) :
    realCharacterLocus (φ '' S) =
      (fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) ⁻¹' realCharacterLocus S := by
  ext α
  simp

end Semiring

section Ring

variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

/-- For a surjective `ℝ`-algebra homomorphism `φ : B →ₐ[ℝ] A` and an additive submonoid
`Q : AddSubmonoid A`, the real character locus of the pullback `Q.comap φ` is the image of
`realCharacterLocus Q` under character precomposition `α ↦ α.comp φ`. -/
theorem realCharacterLocus_comap_of_surjective (φ : B →ₐ[ℝ] A) (hφ : Function.Surjective φ)
    (Q : AddSubmonoid A) :
    realCharacterLocus (Q.comap φ.toRingHom.toAddMonoidHom : Set B) =
      (fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) '' realCharacterLocus (Q : Set A) := by
  ext β
  constructor
  · intro hβ
    have hker : ∀ b ∈ RingHom.ker (φ : B →+* A), β b = 0 := fun b hb ↦ by
      have hφb : φ b = 0 := RingHom.mem_ker.mp hb
      have hpos : 0 ≤ β b := hβ b (by change φ b ∈ Q; rw [hφb]; exact Q.zero_mem)
      have hneg : 0 ≤ β (-b) :=
        hβ (-b) (by change φ (-b) ∈ Q; rw [map_neg, hφb, neg_zero]; exact Q.zero_mem)
      rw [map_neg] at hneg
      linarith
    have hmem : β ∈ Set.range (fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) := by
      rw [AlgHom.range_comp_right_of_surjective φ hφ]
      exact hker
    obtain ⟨α, hcomp⟩ := hmem
    refine ⟨α, fun a ha ↦ ?_, hcomp⟩
    obtain ⟨b, rfl⟩ := hφ a
    have hval : α (φ b) = β b := DFunLike.congr_fun hcomp b
    rw [hval]
    exact hβ b ha
  · rintro ⟨α, hα, rfl⟩ b hb
    exact hα (φ b) hb

end Ring

section CommSemiring

variable {A : Type*} [CommSemiring A] [Algebra ℝ A]

/-- Passing to `AddSubmonoid.quadraticModuleClosure` leaves `AlgHom.realCharacterLocus`
unchanged. -/
@[simp] theorem realCharacterLocus_quadraticModuleClosure (G : Set A) :
    realCharacterLocus (AddSubmonoid.quadraticModuleClosure G : Set A) = realCharacterLocus G := by
  refine Subset.antisymm (realCharacterLocus_anti (AddSubmonoid.subset_quadraticModuleClosure G))
    fun α hα ↦ ?_
  let M : AddSubmonoid A :=
    { carrier := {a | 0 ≤ α a}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add]
        exact add_nonneg ha hb }
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨by simp [M], fun a x hx ↦ by
      change 0 ≤ α (a ^ 2 * x)
      rw [map_mul, map_pow]
      exact mul_nonneg (sq_nonneg _) hx⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr hα

/-- Passing to `Subsemiring.preorderingClosure` leaves `AlgHom.realCharacterLocus` unchanged. -/
@[simp] theorem realCharacterLocus_preorderingClosure (G : Set A) :
    realCharacterLocus (Subsemiring.preorderingClosure G : Set A) = realCharacterLocus G := by
  refine Subset.antisymm (realCharacterLocus_anti (Subsemiring.subset_preorderingClosure G))
    fun α hα ↦ ?_
  let Sα : Subsemiring A := (Subsemiring.nonneg ℝ).comap α.toRingHom
  refine (Subsemiring.preorderingClosure_le_iff (S := Sα)).mpr ⟨fun s hs ↦ ?_, hα⟩
  exact ((Subsemiring.mem_sumSq.mp hs).map α).nonneg

end CommSemiring

section MvPolynomial

variable {σ : Type*}

private lemma mvPolynomialHomeomorph_eval_eq (α : MvPolynomial σ ℝ →ₐ[ℝ] ℝ)
    (f : MvPolynomial σ ℝ) :
    MvPolynomial.eval (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ α) f = α f := by
  have h1 := (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ).symm_apply_apply α
  rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at h1
  exact DFunLike.congr_fun h1 f

/-- Under `TauCeti.PointTopology.mvPolynomialHomeomorph`, `AlgHom.realCharacterLocus S` is the
preimage of `MvPolynomial.basicClosedSet S`. -/
theorem realCharacterLocus_eq_preimage_basicClosedSet (S : Set (MvPolynomial σ ℝ)) :
    realCharacterLocus S =
      (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ) ⁻¹'
        MvPolynomial.basicClosedSet S := by
  ext α
  simp only [mem_realCharacterLocus_iff, mem_preimage, MvPolynomial.mem_basicClosedSet_iff,
    mvPolynomialHomeomorph_eval_eq]

/-- The homeomorphism `TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ` maps
`AlgHom.realCharacterLocus S` onto `MvPolynomial.basicClosedSet S`. -/
theorem image_mvPolynomialHomeomorph_realCharacterLocus (S : Set (MvPolynomial σ ℝ)) :
    TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ '' realCharacterLocus S =
      MvPolynomial.basicClosedSet S := by
  rw [realCharacterLocus_eq_preimage_basicClosedSet,
    (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ).image_preimage]

/-- Compactness of `AlgHom.realCharacterLocus S` on `MvPolynomial σ ℝ` is equivalent to
compactness of `MvPolynomial.basicClosedSet S`. -/
theorem isCompact_realCharacterLocus_iff_basicClosedSet (S : Set (MvPolynomial σ ℝ)) :
    IsCompact (realCharacterLocus S) ↔ IsCompact (MvPolynomial.basicClosedSet S) := by
  rw [← image_mvPolynomialHomeomorph_realCharacterLocus S]
  exact (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ).isCompact_image.symm

end MvPolynomial

end AlgHom

namespace AddSubmonoid

section BoundedIn

variable {A : Type*} [Ring A]

/-- An element `a : A` is *bounded in* `Q : AddSubmonoid A` if `(n : A) - a ∈ Q` and
`(n : A) + a ∈ Q` for some natural number `n : ℕ`. -/
def IsBoundedIn (Q : AddSubmonoid A) (a : A) : Prop :=
  ∃ n : ℕ, (n : A) - a ∈ Q ∧ (n : A) + a ∈ Q

/-- Explicit definitional formula for `AddSubmonoid.IsBoundedIn`. -/
theorem isBoundedIn_def (Q : AddSubmonoid A) (a : A) :
    Q.IsBoundedIn a = ∃ n : ℕ, (n : A) - a ∈ Q ∧ (n : A) + a ∈ Q := rfl

/-- Characterization of `AddSubmonoid.IsBoundedIn`. -/
@[simp, grind =] theorem isBoundedIn_iff {Q : AddSubmonoid A} {a : A} :
    Q.IsBoundedIn a ↔ ∃ n : ℕ, (n : A) - a ∈ Q ∧ (n : A) + a ∈ Q := Iff.rfl

/-- Closure of `AddSubmonoid.IsBoundedIn` under addition. -/
theorem IsBoundedIn.add {Q : AddSubmonoid A} {a b : A} (ha : Q.IsBoundedIn a)
    (hb : Q.IsBoundedIn b) : Q.IsBoundedIn (a + b) := by
  obtain ⟨n₁, h1, h2⟩ := ha
  obtain ⟨n₂, h3, h4⟩ := hb
  refine ⟨n₁ + n₂, ?_, ?_⟩
  · exact (show ((n₁ + n₂ : ℕ) : A) - (a + b) = ((n₁ : A) - a) + ((n₂ : A) - b) by
      push_cast; abel) ▸ Q.add_mem h1 h3
  · exact (show ((n₁ + n₂ : ℕ) : A) + (a + b) = ((n₁ : A) + a) + ((n₂ : A) + b) by
      push_cast; abel) ▸ Q.add_mem h2 h4

/-- Closure of `AddSubmonoid.IsBoundedIn` under negation. -/
theorem IsBoundedIn.neg {Q : AddSubmonoid A} {a : A} (ha : Q.IsBoundedIn a) :
    Q.IsBoundedIn (-a) := by
  obtain ⟨n, h1, h2⟩ := ha
  exact ⟨n, by simpa [sub_neg_eq_add] using h2, by simpa [← sub_eq_add_neg] using h1⟩

/-- Closure of `AddSubmonoid.IsBoundedIn` under subtraction. -/
theorem IsBoundedIn.sub {Q : AddSubmonoid A} {a b : A} (ha : Q.IsBoundedIn a)
    (hb : Q.IsBoundedIn b) : Q.IsBoundedIn (a - b) :=
  (sub_eq_add_neg a b) ▸ ha.add hb.neg

end BoundedIn

section BoundedSubalgebra

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Every quadratic module on a commutative `ℝ`-algebra contains `algebraMap ℝ A r` for all
nonnegative `r : ℝ`. -/
theorem IsQuadraticModule.algebraMap_mem {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule)
    {r : ℝ} (hr : 0 ≤ r) : algebraMap ℝ A r ∈ Q :=
  (show algebraMap ℝ A r = algebraMap ℝ A (Real.sqrt r) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hr]) ▸ hQ.sq_mem _

/-- Every quadratic module on a commutative `ℝ`-algebra is closed under scalar multiplication by
nonnegative reals. -/
theorem IsQuadraticModule.smul_mem {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule)
    {r : ℝ} (hr : 0 ≤ r) {x : A} (hx : x ∈ Q) : r • x ∈ Q :=
  (show r • x = algebraMap ℝ A (Real.sqrt r) ^ 2 * x by
    rw [Algebra.smul_def, ← map_pow, Real.sq_sqrt hr]) ▸ hQ.sq_mul_mem _ hx

/-- For a quadratic module `Q` on a commutative `ℝ`-algebra `A`, an element `a : A` is bounded in
`Q` if and only if `(N : A) - a ^ 2 ∈ Q` for some `N : ℕ`. -/
theorem isBoundedIn_iff_exists_sq_sub {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule) (a : A) :
    Q.IsBoundedIn a ↔ ∃ N : ℕ, (N : A) - a ^ 2 ∈ Q := by
  constructor
  · rintro ⟨N, h1, h2⟩
    have h1' : ((N + 1 : ℕ) : A) - a ∈ Q :=
      (show ((N + 1 : ℕ) : A) - a = ((N : A) - a) + 1 by push_cast; ring) ▸
        Q.add_mem h1 hQ.one_mem
    have h2' : ((N + 1 : ℕ) : A) + a ∈ Q :=
      (show ((N + 1 : ℕ) : A) + a = ((N : A) + a) + 1 by push_cast; ring) ▸
        Q.add_mem h2 hQ.one_mem
    refine ⟨2 * (N + 1) ^ 3, ?_⟩
    exact (show ((2 * (N + 1) ^ 3 : ℕ) : A) - a ^ 2 =
        ((((N + 1 : ℕ) : A) - a) ^ 2 * (((N + 1 : ℕ) : A) + a) +
          (((N + 1 : ℕ) : A) + a) ^ 2 * (((N + 1 : ℕ) : A) - a)) +
          ((2 * (N : ℝ) + 1) • (a ^ 2)) by
      rw [Algebra.smul_def, map_add, map_mul, map_ofNat, map_natCast, map_one]; push_cast; ring) ▸
      Q.add_mem (Q.add_mem (hQ.sq_mul_mem _ h2') (hQ.sq_mul_mem _ h1'))
        (hQ.smul_mem (by positivity) (hQ.sq_mem a))
  · rintro ⟨N, hN⟩
    have hsub : ((N + 1 : ℕ) : A) - 2 * a ∈ Q :=
      (show ((N + 1 : ℕ) : A) - 2 * a = ((N : A) - a ^ 2) + (a - 1) ^ 2 by push_cast; ring) ▸
        Q.add_mem hN (hQ.sq_mem (a - 1))
    have hadd : ((N + 1 : ℕ) : A) + 2 * a ∈ Q :=
      (show ((N + 1 : ℕ) : A) + 2 * a = ((N : A) - a ^ 2) + (a + 1) ^ 2 by push_cast; ring) ▸
        Q.add_mem hN (hQ.sq_mem (a + 1))
    have hhalf :
        2⁻¹ * ((N + 1 : ℕ) : ℝ) + 2⁻¹ * ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      ring
    have hscale : ∀ u : A, (2⁻¹ : ℝ) • (((N + 1 : ℕ) : A) + 2 * u) +
        algebraMap ℝ A (2⁻¹ * ((N + 1 : ℕ) : ℝ)) = ((N + 1 : ℕ) : A) + u := fun u ↦ by
      rw [smul_add, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
        ← map_ofNat (algebraMap ℝ A) 2, ← map_mul,
        show (2⁻¹ : ℝ) * 2 = 1 by norm_num, map_one, one_mul,
        ← map_natCast (algebraMap ℝ A) (N + 1), ← map_mul, add_right_comm, ← map_add, hhalf,
        map_natCast]
    refine ⟨N + 1, ?_, ?_⟩
    · have h1 := hscale (-a)
      rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact h1 ▸ Q.add_mem (hQ.smul_mem (by positivity) hsub) (hQ.algebraMap_mem (by positivity))
    · exact (hscale a) ▸
        Q.add_mem (hQ.smul_mem (by positivity) hadd) (hQ.algebraMap_mem (by positivity))

namespace IsQuadraticModule

/-- The `ℝ`-subalgebra of elements bounded in a quadratic module `Q` on a commutative
`ℝ`-algebra `A`. -/
def boundedSubalgebra {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule) : Subalgebra ℝ A where
  carrier := {a : A | Q.IsBoundedIn a}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simpa [one_add_one_eq_two] using hQ.natCast_mem 2⟩
  add_mem' := fun ha hb ↦ ha.add hb
  algebraMap_mem' r := ⟨⌈|r|⌉₊,
    (show (⌈|r|⌉₊ : A) - algebraMap ℝ A r = algebraMap ℝ A ((⌈|r|⌉₊ : ℝ) - r) by
      rw [map_sub, map_natCast]) ▸
      hQ.algebraMap_mem (by linarith [Nat.le_ceil |r|, le_abs_self r]),
    (show (⌈|r|⌉₊ : A) + algebraMap ℝ A r = algebraMap ℝ A ((⌈|r|⌉₊ : ℝ) + r) by
      rw [map_add, map_natCast]) ▸
      hQ.algebraMap_mem (by linarith [Nat.le_ceil |r|, neg_le_abs r])⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ks, hss⟩ := (isBoundedIn_iff_exists_sq_sub hQ (a + b)).mp (ha.add hb)
    obtain ⟨kd, hds⟩ := (isBoundedIn_iff_exists_sq_sub hQ (a - b)).mp (ha.sub hb)
    have hsa : (ks : A) + (a + b) ^ 2 ∈ Q := Q.add_mem (hQ.natCast_mem ks) (hQ.sq_mem _)
    have hda : (kd : A) + (a - b) ^ 2 ∈ Q := Q.add_mem (hQ.natCast_mem kd) (hQ.sq_mem _)
    have h4inv : (4⁻¹ : ℝ) • ((4 : A) * (a * b)) = a * b := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℝ A) 4, ← map_mul]
      norm_num
    have hrem : ((ks + kd : ℕ) : A) =
        (4⁻¹ : ℝ) • ((ks : A) + (kd : A)) +
          algebraMap ℝ A (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) := by
      rw [Algebra.smul_def, ← map_natCast (algebraMap ℝ A) (ks + kd),
        ← map_natCast (algebraMap ℝ A) ks, ← map_natCast (algebraMap ℝ A) kd,
        ← map_add, ← map_mul, ← map_add]
      congr 1; push_cast; ring
    have hrem_mem : algebraMap ℝ A (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) ∈ Q :=
      hQ.algebraMap_mem (by positivity)
    refine ⟨ks + kd, ?_, ?_⟩
    · exact (show ((ks + kd : ℕ) : A) - a * b = (4⁻¹ : ℝ) •
          (((ks : A) - (a + b) ^ 2) + ((kd : A) + (a - b) ^ 2)) +
          algebraMap ℝ A (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) by
        rw [hrem, ← h4inv, add_sub_right_comm, ← smul_sub]
        congr 2; ring) ▸
        Q.add_mem (hQ.smul_mem (by positivity) (Q.add_mem hss hda)) hrem_mem
    · exact (show ((ks + kd : ℕ) : A) + a * b = (4⁻¹ : ℝ) •
          (((ks : A) + (a + b) ^ 2) + ((kd : A) - (a - b) ^ 2)) +
          algebraMap ℝ A (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) by
        rw [hrem, ← h4inv, add_right_comm, ← smul_add]
        congr 2; ring) ▸
        Q.add_mem (hQ.smul_mem (by positivity) (Q.add_mem hsa hds)) hrem_mem

/-- Explicit carrier formula for `AddSubmonoid.IsQuadraticModule.boundedSubalgebra`. -/
theorem boundedSubalgebra_def {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule) :
    (hQ.boundedSubalgebra : Set A) = {a : A | Q.IsBoundedIn a} := rfl

/-- Membership characterization of `AddSubmonoid.IsQuadraticModule.boundedSubalgebra`. -/
@[simp, grind =] theorem mem_boundedSubalgebra_iff {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule)
    {a : A} : a ∈ hQ.boundedSubalgebra ↔ Q.IsBoundedIn a := Iff.rfl

/-- Every scalar `algebraMap ℝ A r` lies in `hQ.boundedSubalgebra`. -/
theorem algebraMap_mem_boundedSubalgebra {Q : AddSubmonoid A} (hQ : Q.IsQuadraticModule) (r : ℝ) :
    algebraMap ℝ A r ∈ hQ.boundedSubalgebra :=
  hQ.boundedSubalgebra.algebraMap_mem r

end IsQuadraticModule

end BoundedSubalgebra

section ArchimedeanOn

variable {A : Type*} [CommRing A]

/-- An additive submonoid `Q` of a commutative ring `A` is *Archimedean* (`Q.IsArchimedeanOn`)
if `Q` is a quadratic module and every `a : A` is bounded above in `Q` by some natural number
`(n : A) - a ∈ Q`. -/
def IsArchimedeanOn (Q : AddSubmonoid A) : Prop :=
  Q.IsQuadraticModule ∧ ∀ a : A, ∃ n : ℕ, (n : A) - a ∈ Q

/-- Explicit definitional formula for `AddSubmonoid.IsArchimedeanOn`. -/
theorem isArchimedeanOn_def (Q : AddSubmonoid A) :
    Q.IsArchimedeanOn = (Q.IsQuadraticModule ∧ ∀ a : A, ∃ n : ℕ, (n : A) - a ∈ Q) := rfl

/-- Characterization of `AddSubmonoid.IsArchimedeanOn`. -/
@[simp, grind =] theorem isArchimedeanOn_iff {Q : AddSubmonoid A} :
    Q.IsArchimedeanOn ↔
      Q.IsQuadraticModule ∧ ∀ a : A, ∃ n : ℕ, (n : A) - a ∈ Q := Iff.rfl

/-- On `MvPolynomial σ ℝ`, `AddSubmonoid.IsArchimedeanOn` coincides with
`AddSubmonoid.IsArchimedeanQuadraticModule`. -/
theorem isArchimedeanOn_iff_isArchimedeanQuadraticModule {σ : Type*}
    {M : AddSubmonoid (MvPolynomial σ ℝ)} :
    M.IsArchimedeanOn ↔ M.IsArchimedeanQuadraticModule := Iff.rfl

/-- Monotonicity of `IsArchimedeanOn` among quadratic modules. -/
theorem IsArchimedeanOn.mono {Q M : AddSubmonoid A} (hQ : Q.IsArchimedeanOn) (hQM : Q ≤ M)
    (hM : M.IsQuadraticModule) : M.IsArchimedeanOn :=
  ⟨hM, fun a ↦ let ⟨n, hn⟩ := hQ.2 a; ⟨n, hQM hn⟩⟩

/-- A quadratic module `Q` is Archimedean if and only if every element of `A` is bounded in `Q`. -/
theorem isArchimedeanOn_iff_forall_isBoundedIn {Q : AddSubmonoid A} :
    Q.IsArchimedeanOn ↔ Q.IsQuadraticModule ∧ ∀ a : A, Q.IsBoundedIn a := by
  refine ⟨fun ⟨hQ, hall⟩ ↦ ⟨hQ, fun a ↦ ?_⟩,
    fun ⟨hQ, hall⟩ ↦ ⟨hQ, fun a ↦ ?_⟩⟩
  · obtain ⟨n₁, h1⟩ := hall a
    obtain ⟨n₂, h2⟩ := hall (-a)
    rw [sub_neg_eq_add] at h2
    refine ⟨n₁ + n₂, ?_, ?_⟩
    · exact (show ((n₁ + n₂ : ℕ) : A) - a = ((n₁ : A) - a) + (n₂ : A) by
        push_cast; ring) ▸ Q.add_mem h1 (hQ.natCast_mem n₂)
    · exact (show ((n₁ + n₂ : ℕ) : A) + a = ((n₂ : A) + a) + (n₁ : A) by
        push_cast; ring) ▸ Q.add_mem h2 (hQ.natCast_mem n₁)
  · obtain ⟨n, hn, -⟩ := hall a
    exact ⟨n, hn⟩

/-- Pulling back an Archimedean quadratic module along any ring homomorphism preserves
`IsArchimedeanOn`. -/
theorem IsArchimedeanOn.comap {B : Type*} [CommRing B] {Q : AddSubmonoid A}
    (hQ : Q.IsArchimedeanOn) (φ : B →+* A) :
    (Q.comap φ.toAddMonoidHom).IsArchimedeanOn := by
  refine ⟨isQuadraticModule_iff.mpr ⟨by change φ 1 ∈ Q; rw [map_one]; exact hQ.1.one_mem,
    fun b x hx ↦ by
      change φ (b ^ 2 * x) ∈ Q
      rw [map_mul, map_pow]
      exact hQ.1.sq_mul_mem (φ b) hx⟩, fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := hQ.2 (φ b)
  refine ⟨n, ?_⟩
  change φ ((n : B) - b) ∈ Q
  rwa [map_sub, map_natCast]

/-- Pushing forward an Archimedean quadratic module along a surjective ring homomorphism preserves
`IsArchimedeanOn`. -/
theorem IsArchimedeanOn.map_of_surjective {B : Type*} [CommRing B] {M : AddSubmonoid B}
    (hM : M.IsArchimedeanOn) {φ : B →+* A} (hφ : Function.Surjective φ) :
    (M.map φ.toAddMonoidHom).IsArchimedeanOn := by
  refine ⟨isQuadraticModule_iff.mpr ⟨⟨1, hM.1.one_mem, map_one φ⟩, ?_⟩, fun a ↦ ?_⟩
  · rintro a _ ⟨y, hy, rfl⟩
    obtain ⟨b, rfl⟩ := hφ a
    exact ⟨b ^ 2 * y, hM.1.sq_mul_mem b hy, by simp⟩
  · obtain ⟨b, rfl⟩ := hφ a
    obtain ⟨n, hn⟩ := hM.2 b
    exact ⟨n, (n : B) - b, hn, by simp⟩

end ArchimedeanOn

section ArchimedeanAlgebra

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- On a commutative `ℝ`-algebra, `Q` is Archimedean if and only if `Q` is a quadratic module
bounding every square `a ^ 2` from above by a natural number. -/
theorem isArchimedeanOn_iff_forall_sq_bounded {Q : AddSubmonoid A} :
    Q.IsArchimedeanOn ↔
      Q.IsQuadraticModule ∧ ∀ a : A, ∃ N : ℕ, (N : A) - a ^ 2 ∈ Q := by
  rw [isArchimedeanOn_iff_forall_isBoundedIn]
  exact and_congr_right fun hQ ↦ forall_congr' fun a ↦ isBoundedIn_iff_exists_sq_sub hQ a

/-- If `G` generates `A` as an `ℝ`-algebra, then `Q` is Archimedean if and only if `Q` is a
quadratic module bounding `g ^ 2` from above by a natural number for every `g ∈ G`. -/
theorem isArchimedeanOn_iff_of_adjoin_eq_top {G : Set A} (hG : Algebra.adjoin ℝ G = ⊤)
    {Q : AddSubmonoid A} :
    Q.IsArchimedeanOn ↔
      Q.IsQuadraticModule ∧ ∀ g ∈ G, ∃ N : ℕ, (N : A) - g ^ 2 ∈ Q := by
  refine ⟨fun h ↦ let ⟨hQ, hall⟩ := isArchimedeanOn_iff_forall_sq_bounded.mp h;
      ⟨hQ, fun g _ ↦ hall g⟩,
    fun ⟨hQ, hg⟩ ↦ isArchimedeanOn_iff_forall_isBoundedIn.mpr ⟨hQ, fun a ↦ ?_⟩⟩
  have hle : Algebra.adjoin ℝ G ≤ hQ.boundedSubalgebra :=
    Algebra.adjoin_le fun g hmem ↦ (isBoundedIn_iff_exists_sq_sub hQ g).mpr (hg g hmem)
  rw [hG, top_le_iff] at hle
  have ha : a ∈ hQ.boundedSubalgebra := hle ▸ Algebra.mem_top
  exact (hQ.mem_boundedSubalgebra_iff).mp ha

/-- If a finite set `s : Finset A` generates `A` as an `ℝ`-algebra, then `Q` is Archimedean if and
only if `Q` is a quadratic module containing `(N : A) - ∑ g ∈ s, g ^ 2` for some `N : ℕ`. -/
theorem isArchimedeanOn_iff_sum_sq_of_finset_adjoin_eq_top {s : Finset A}
    (hs : Algebra.adjoin ℝ (s : Set A) = ⊤) {Q : AddSubmonoid A} :
    Q.IsArchimedeanOn ↔
      Q.IsQuadraticModule ∧ ∃ N : ℕ, (N : A) - ∑ g ∈ s, g ^ 2 ∈ Q := by
  refine ⟨fun ⟨hQ, hall⟩ ↦ ⟨hQ, hall _⟩, fun ⟨hQ, N, hN⟩ ↦
    (isArchimedeanOn_iff_of_adjoin_eq_top hs).mpr ⟨hQ, fun g hg ↦ ⟨N, ?_⟩⟩⟩
  classical
  have hg' : g ∈ s := hg
  exact (show (N : A) - g ^ 2 = ((N : A) - ∑ x ∈ s, x ^ 2) + ∑ x ∈ s.erase g, x ^ 2 by
    rw [← Finset.add_sum_erase s (fun x : A ↦ x ^ 2) hg']; ring) ▸
    Q.add_mem hN (hQ.mem_of_isSumSq (IsSumSq.sum_sq _ _))

/-- The real character locus of an Archimedean quadratic module on a commutative `ℝ`-algebra is
compact in `TauCeti.PointTopology`. -/
theorem IsArchimedeanOn.isCompact_realCharacterLocus {Q : AddSubmonoid A}
    (hQ : Q.IsArchimedeanOn) :
    IsCompact (AlgHom.realCharacterLocus (Q : Set A)) := by
  have hadj : Algebra.adjoin ℝ (Set.range (id : A → A)) = ⊤ :=
    eq_top_iff.mpr fun a _ ↦ Algebra.subset_adjoin (Set.mem_range_self a)
  have he : IsClosedEmbedding fun (α : A →ₐ[ℝ] ℝ) (a : A) ↦ α a :=
    TauCeti.PointTopology.isClosedEmbedding_eval_generators (k := ℝ) (R := ℝ) hadj
  have hbd : ∀ a : A, ∃ N : ℕ, (N : A) - a ∈ Q ∧ (N : A) + a ∈ Q :=
    (isArchimedeanOn_iff_forall_isBoundedIn.mp hQ).2
  choose N hN using hbd
  have himg_compact : IsCompact ((fun (α : A →ₐ[ℝ] ℝ) (a : A) ↦ α a) ''
      AlgHom.realCharacterLocus (Q : Set A)) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun a : A ↦ isCompact_Icc (a := -(N a : ℝ)) (b := (N a : ℝ)))
      (he.isClosedMap _ (AlgHom.isClosed_realCharacterLocus (Q : Set A))) ?_
    rintro _ ⟨α, hα, rfl⟩ a _
    have h1 : 0 ≤ α ((N a : A) - a) := hα _ (hN a).1
    have h2 : 0 ≤ α ((N a : A) + a) := hα _ (hN a).2
    rw [map_sub, map_natCast] at h1
    rw [map_add, map_natCast] at h2
    exact ⟨by linarith, by linarith⟩
  exact he.isEmbedding.isInducing.isCompact_iff.mpr himg_compact

/-- Restricting an Archimedean quadratic module `Q` on `A` to any `ℝ`-subalgebra `S` yields an
Archimedean quadratic module on `S`. -/
theorem IsArchimedeanOn.comap_subalgebra {Q : AddSubmonoid A} (hQ : Q.IsArchimedeanOn)
    (S : Subalgebra ℝ A) :
    (Q.comap S.val.toRingHom.toAddMonoidHom).IsArchimedeanOn :=
  hQ.comap S.val.toRingHom

/-- **Finite-Type Putinar Positivstellensatz**: on a finite-type commutative `ℝ`-algebra `A`, if
`Q` is an Archimedean quadratic module and `0 < α a` for every real character
`α ∈ AlgHom.realCharacterLocus Q`, then `a ∈ Q`. -/
theorem IsArchimedeanOn.mem_of_forall_eval_pos_of_finiteType [Algebra.FiniteType ℝ A]
    {Q : AddSubmonoid A} (hQ : Q.IsArchimedeanOn) {a : A}
    (ha : ∀ α ∈ AlgHom.realCharacterLocus (Q : Set A), 0 < α a) :
    a ∈ Q := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := A)
  let φ : MvPolynomial s ℝ →ₐ[ℝ] A := MvPolynomial.aeval (Subtype.val : s → A)
  have hφ : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    simpa using hs
  let M : AddSubmonoid (MvPolynomial s ℝ) := Q.comap φ.toRingHom.toAddMonoidHom
  have hM : M.IsArchimedeanQuadraticModule :=
    isArchimedeanOn_iff_isArchimedeanQuadraticModule.mp (hQ.comap φ.toRingHom)
  obtain ⟨f, rfl⟩ := hφ a
  have hf_pos : ∀ x ∈ MvPolynomial.basicClosedSet (M : Set (MvPolynomial s ℝ)),
      0 < MvPolynomial.eval x f := fun x hx ↦ by
    have hβ : (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ s).symm x ∈
        AlgHom.realCharacterLocus (M : Set (MvPolynomial s ℝ)) := by
      rw [AlgHom.realCharacterLocus_eq_preimage_basicClosedSet, Set.mem_preimage,
        (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ s).apply_symm_apply]
      exact hx
    rw [AlgHom.realCharacterLocus_comap_of_surjective φ hφ Q] at hβ
    obtain ⟨α, hα, hcomp⟩ := hβ
    have heval : MvPolynomial.eval x f = α (φ f) := by
      have h1 : (α.comp φ) f =
          ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ s).symm x) f :=
        DFunLike.congr_fun hcomp f
      simpa [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] using h1.symm
    rw [heval]
    exact ha α hα
  exact MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM hf_pos

end ArchimedeanAlgebra

end AddSubmonoid

namespace Subsemiring

section FiniteTypeWormann

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- **Finite-Type Wörmann Theorem**: on a finite-type commutative `ℝ`-algebra `A`, for any finite
generator set `G ⊆ A`, the real character locus `AlgHom.realCharacterLocus G` is compact in
`TauCeti.PointTopology` if and only if `(Subsemiring.preorderingClosure G).toAddSubmonoid` is
Archimedean. -/
theorem isCompact_realCharacterLocus_iff_isArchimedeanOn_of_finiteType [Algebra.FiniteType ℝ A]
    {G : Set A} (hG : G.Finite) :
    IsCompact (AlgHom.realCharacterLocus G) ↔
      (Subsemiring.preorderingClosure G).toAddSubmonoid.IsArchimedeanOn := by
  refine ⟨fun hK ↦ ?_, fun hArch ↦ ?_⟩
  · obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := A)
    let φ : MvPolynomial s ℝ →ₐ[ℝ] A := MvPolynomial.aeval (Subtype.val : s → A)
    have hφ : Function.Surjective φ := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
      simpa using hs
    have hnoeth : IsNoetherianRing (MvPolynomial s ℝ) := inferInstance
    obtain ⟨K₀, hK₀⟩ := hnoeth.noetherian (RingHom.ker φ.toRingHom)
    have hlift : ∀ g : G, ∃ p : MvPolynomial s ℝ, φ p = g.val := fun g ↦ hφ g.val
    choose lift hlift_eq using hlift
    have : Finite G := hG.to_subtype
    let Glift : Set (MvPolynomial s ℝ) := Set.range lift
    let G' : Set (MvPolynomial s ℝ) := Glift ∪ (K₀ : Set (MvPolynomial s ℝ)) ∪
      (Neg.neg '' (K₀ : Set (MvPolynomial s ℝ)))
    have hG'_fin : G'.Finite :=
      ((Set.finite_range lift).union K₀.finite_toSet).union (K₀.finite_toSet.image Neg.neg)
    let e : (A →ₐ[ℝ] ℝ) → (s → ℝ) := fun α i ↦ α i.val
    have he_cont : Continuous e :=
      continuous_pi fun i ↦ TauCeti.PointTopology.continuous_eval i.val
    have heval_comp (α : A →ₐ[ℝ] ℝ) (q : MvPolynomial s ℝ) :
        MvPolynomial.eval (e α) q = α (φ q) := by
      change MvPolynomial.aeval (fun i : s ↦ α i.val) q = α (MvPolynomial.aeval Subtype.val q)
      rw [← MvPolynomial.comp_aeval_apply]
    have himg : e '' AlgHom.realCharacterLocus G = MvPolynomial.basicClosedSet G' := by
      ext x
      constructor
      · rintro ⟨α, hα, rfl⟩ q hq
        rw [heval_comp]
        rcases hq with (⟨g, rfl⟩ | hqK) | ⟨k, hkK, rfl⟩
        · rw [hlift_eq]; exact hα g.val g.property
        · have hmem : q ∈ RingHom.ker φ.toRingHom := hK₀ ▸ Ideal.subset_span hqK
          rw [show φ q = 0 from RingHom.mem_ker.mp hmem, map_zero]
        · have hmem : k ∈ RingHom.ker φ.toRingHom := hK₀ ▸ Ideal.subset_span hkK
          rw [map_neg, show φ k = 0 from RingHom.mem_ker.mp hmem, neg_zero, map_zero]
      · intro hx
        have hker_le : RingHom.ker φ.toRingHom ≤
            RingHom.ker (MvPolynomial.aeval x : MvPolynomial s ℝ →ₐ[ℝ] ℝ).toRingHom := by
          rw [← hK₀, Ideal.span_le]
          intro k hk
          change MvPolynomial.eval x k = 0
          have hpos : 0 ≤ MvPolynomial.eval x k := hx k (Or.inl (Or.inr hk))
          have hneg : 0 ≤ MvPolynomial.eval x (-k) := hx (-k) (Or.inr ⟨k, hk, rfl⟩)
          rw [map_neg] at hneg
          linarith
        let α : A →ₐ[ℝ] ℝ :=
          AlgHom.liftOfSurjective φ hφ (MvPolynomial.aeval x) hker_le
        have hα_comp (q : MvPolynomial s ℝ) : α (φ q) = MvPolynomial.eval x q :=
          AlgHom.liftOfSurjective_apply φ hφ (MvPolynomial.aeval x) _ q
        refine ⟨α, fun g hg ↦ ?_, ?_⟩
        · have h1 := hα_comp (lift ⟨g, hg⟩)
          rw [hlift_eq ⟨g, hg⟩] at h1
          rw [h1]
          exact hx _ (Or.inl (Or.inl ⟨⟨g, hg⟩, rfl⟩))
        · funext i
          have h1 := hα_comp (MvPolynomial.X i)
          simpa [e, φ] using h1
    have hK' : IsCompact (MvPolynomial.basicClosedSet G') := himg ▸ hK.image he_cont
    have hArch' : (Subsemiring.preorderingClosure G').toAddSubmonoid.IsArchimedeanOn :=
      AddSubmonoid.isArchimedeanOn_iff_isArchimedeanQuadraticModule.mpr
        ((MvPolynomial.isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure
          hG'_fin).mp hK')
    have hmap_arch := hArch'.map_of_surjective (φ := φ.toRingHom) hφ
    have hle : (Subsemiring.preorderingClosure G').map φ.toRingHom ≤
        Subsemiring.preorderingClosure G := by
      rw [Subsemiring.map_le_iff_le_comap, Subsemiring.preorderingClosure_le_iff]
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
      · exact Subsemiring.sumSq_le_preorderingClosure G
          (Subsemiring.mem_sumSq.mpr ((Subsemiring.mem_sumSq.mp hq).map φ))
      · change φ q ∈ Subsemiring.preorderingClosure G
        rcases hq with (⟨g, rfl⟩ | hqK) | ⟨k, hkK, rfl⟩
        · rw [hlift_eq]; exact Subsemiring.subset_preorderingClosure G g.property
        · have hmem : q ∈ RingHom.ker φ.toRingHom := hK₀ ▸ Ideal.subset_span hqK
          rw [show φ q = 0 from RingHom.mem_ker.mp hmem]
          exact (Subsemiring.preorderingClosure G).zero_mem
        · have hmem : k ∈ RingHom.ker φ.toRingHom := hK₀ ▸ Ideal.subset_span hkK
          rw [map_neg, show φ k = 0 from RingHom.mem_ker.mp hmem, neg_zero]
          exact (Subsemiring.preorderingClosure G).zero_mem
    have hqm : (Subsemiring.preorderingClosure G).toAddSubmonoid.IsQuadraticModule :=
      Subsemiring.isQuadraticModule_toAddSubmonoid_iff.mpr
        (Subsemiring.sumSq_le_preorderingClosure G)
    exact hmap_arch.mono (fun _ ⟨q, hq, hEq⟩ ↦ hle ⟨q, hq, hEq⟩) hqm
  · rw [← AlgHom.realCharacterLocus_preorderingClosure G]
    exact hArch.isCompact_realCharacterLocus

/-- If `T : Subsemiring A` contains all sums of squares and its restriction to every finitely
generated `ℝ`-subalgebra `S` is a finitely generated preordering with compact real character
locus, then `T.toAddSubmonoid` is Archimedean in `A`. -/
theorem isArchimedeanOn_of_forall_fg_subalgebra {T : Subsemiring A} (hT : .sumSq A ≤ T)
    (hfg : ∀ (S : Subalgebra ℝ A), Algebra.FiniteType ℝ S →
      (∃ G : Set S, G.Finite ∧ Subsemiring.preorderingClosure G = T.comap S.val.toRingHom) ∧
      IsCompact (AlgHom.realCharacterLocus (T.comap S.val.toRingHom : Set S))) :
    T.toAddSubmonoid.IsArchimedeanOn := by
  refine ⟨Subsemiring.isQuadraticModule_toAddSubmonoid_iff.mpr hT, fun a ↦ ?_⟩
  let S : Subalgebra ℝ A := Algebra.adjoin ℝ ({a} : Set A)
  have hS : Algebra.FiniteType ℝ S :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton a)
  obtain ⟨⟨G, hG_fin, hG_eq⟩, hK⟩ := hfg S hS
  have hKG : IsCompact (AlgHom.realCharacterLocus G) := by
    rwa [← AlgHom.realCharacterLocus_preorderingClosure G, hG_eq]
  have hArchS : (Subsemiring.preorderingClosure G).toAddSubmonoid.IsArchimedeanOn :=
    (isCompact_realCharacterLocus_iff_isArchimedeanOn_of_finiteType hG_fin).mp hKG
  rw [hG_eq] at hArchS
  obtain ⟨n, hn⟩ := hArchS.2 ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  exact ⟨n, by simpa using hn⟩

end FiniteTypeWormann

end Subsemiring

namespace AddSubmonoid

section Witnesses

/-- Non-vacuity witness on `Polynomial ℝ`: the quadratic module generated by `1 - X ^ 2` is
Archimedean and does not contain `-1`. -/
theorem isArchimedeanOn_quadraticModuleClosure_one_sub_X_sq :
    (AddSubmonoid.quadraticModuleClosure
      {(1 : Polynomial ℝ) - Polynomial.X ^ 2}).IsArchimedeanOn ∧
      (-1 : Polynomial ℝ) ∉
        AddSubmonoid.quadraticModuleClosure {(1 : Polynomial ℝ) - Polynomial.X ^ 2} := by
  have hadj : Algebra.adjoin ℝ ({Polynomial.X} : Set (Polynomial ℝ)) = ⊤ :=
    Polynomial.adjoin_X
  refine ⟨(isArchimedeanOn_iff_of_adjoin_eq_top hadj).mpr
    ⟨isQuadraticModule_quadraticModuleClosure _, fun g hg ↦ ?_⟩, fun hmem ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hg]
    exact ⟨1, subset_quadraticModuleClosure _ (by simp)⟩
  · have hα : Polynomial.aeval (0 : ℝ) ∈ AlgHom.realCharacterLocus
        (AddSubmonoid.quadraticModuleClosure {(1 : Polynomial ℝ) - Polynomial.X ^ 2} :
          Set (Polynomial ℝ)) := by
      rw [AlgHom.realCharacterLocus_quadraticModuleClosure]
      simp
    have hge := hα (-1) hmem
    simp at hge
    linarith

/-- Non-tautology witness on `Polynomial ℝ`: `AddSubmonoid.sumSq (Polynomial ℝ)` is not
Archimedean. -/
theorem not_isArchimedeanOn_sumSq_polynomial :
    ¬ (AddSubmonoid.sumSq (Polynomial ℝ)).IsArchimedeanOn := by
  rintro ⟨-, hall⟩
  obtain ⟨N, hN⟩ := hall Polynomial.X
  have hge : 0 ≤ Polynomial.eval ((N : ℝ) + 1) ((N : Polynomial ℝ) - Polynomial.X) :=
    ((AddSubmonoid.mem_sumSq.mp hN).map (Polynomial.evalRingHom ((N : ℝ) + 1))).nonneg
  simp only [Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X] at hge
  linarith

end Witnesses

end AddSubmonoid
