module

public import PaperLib.Algebra.Lie.FreeMetabelian.Defs
public import PaperLib.Algebra.Lie.FreeMetabelian.FoxDeriv

import TauCeti.Algebra.DirectSum.Internal

/-!
# Commutator Subspace, Cyclic Equivalence, Base-Change Descent, and Word Grading

This module develops the cyclic-trace characterization of the commutator subspace `[A, A]` in a
free associative algebra `FreeAlgebra R X`, base-change descent along injective ring homomorphisms,
and the word-length grading and ideals used by the Bryant--Drensky trace calculus:

1. **Commutator subspace and cyclic equivalence**:
   `FreeAlgebra.commutatorSubspace`, `FreeAlgebra.CyclicRel`,
   `FreeAlgebra.mem_commutatorSubspace_iff`,
   `FreeAlgebra.matrix_trace_mul_sub_mul_mem_commutatorSubspace`,
   `FreeAlgebra.ι_mul_ι_not_mem_commutatorSubspace`, and
   `FreeAlgebra.mul_commutator_not_mem_commutatorSubspace`.
2. **Base-ring change and descent**:
   `FreeAlgebra.baseChangeRingHom`, `FreeAlgebra.leftFoxDeriv_baseChangeRingHom`, and
   `FreeAlgebra.mem_commutatorSubspace_of_baseChangeRingHom`.
3. **Word-length grading and ideals**:
   `FreeAlgebra.wordGrade`, `FreeAlgebra.wordProj`, `FreeAlgebra.wordGeIdeal`,
   `FreeAlgebra.wordProj_leftFoxDeriv`, `FreeAlgebra.wordProj_commutatorSubspace`,
   `FreeLieAlgebra.wordProj_toFreeAlgebra`, and `FreeLieAlgebra.toFreeAlgebra_mem_wordGeIdeal`.

## Main declarations

* `FreeAlgebra.commutatorSubspace`, `FreeAlgebra.CyclicRel`,
  `FreeAlgebra.mem_commutatorSubspace_iff`,
  `FreeAlgebra.matrix_trace_mul_sub_mul_mem_commutatorSubspace`.
* `FreeAlgebra.baseChangeRingHom`, `FreeAlgebra.leftFoxDeriv_baseChangeRingHom`,
  `FreeAlgebra.mem_commutatorSubspace_of_baseChangeRingHom`.
* `FreeAlgebra.ι_mul_ι_not_mem_commutatorSubspace`,
  `FreeAlgebra.mul_commutator_not_mem_commutatorSubspace`.
* `FreeAlgebra.wordGrade`, `FreeAlgebra.wordProj`, `FreeAlgebra.wordGeIdeal`,
  `FreeAlgebra.wordProj_leftFoxDeriv`, `FreeLieAlgebra.wordProj_toFreeAlgebra`,
  `FreeLieAlgebra.toFreeAlgebra_mem_wordGeIdeal`.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum Matrix

noncomputable section

namespace FreeAlgebra

/-! ### 1. Commutator Subspace and Cyclic Equivalence -/

section CommutatorSubspace

variable (R X : Type*) [CommRing R]

/-- The `R`-submodule `[A, A]` of `FreeAlgebra R X` spanned by all associative commutators
`f * g - g * f`. -/
def commutatorSubspace : Submodule R (FreeAlgebra R X) :=
  Submodule.span R { f * g - g * f | (f : FreeAlgebra R X) (g : FreeAlgebra R X) }

/-- Definitional expansion of `FreeAlgebra.commutatorSubspace`. -/
theorem commutatorSubspace_def :
    commutatorSubspace R X =
      Submodule.span R { f * g - g * f | (f : FreeAlgebra R X) (g : FreeAlgebra R X) } := rfl

variable {R X}

/-- Every associative commutator `f * g - g * f` belongs to `commutatorSubspace R X`. -/
theorem lie_mem_commutatorSubspace (f g : FreeAlgebra R X) :
    f * g - g * f ∈ commutatorSubspace R X :=
  Submodule.subset_span ⟨f, g, rfl⟩

/-- Every `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] FreeAlgebra R Y` preserves
`commutatorSubspace`. -/
theorem map_mem_commutatorSubspace {Y : Type*} (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    {f : FreeAlgebra R X} (hf : f ∈ commutatorSubspace R X) :
    φ f ∈ commutatorSubspace R Y := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, b, rfl⟩ := h
    rw [map_sub, map_mul, map_mul]; exact lie_mem_commutatorSubspace (φ a) (φ b)
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- For any matrices `A : Matrix m n (FreeAlgebra R X)` and `B : Matrix n m (FreeAlgebra R X)`,
`Matrix.trace (A * B) - Matrix.trace (B * A)` lies in `commutatorSubspace R X`. -/
theorem matrix_trace_mul_sub_mul_mem_commutatorSubspace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (FreeAlgebra R X)) (B : Matrix n m (FreeAlgebra R X)) :
    Matrix.trace (A * B) - Matrix.trace (B * A) ∈ commutatorSubspace R X := by
  have heq : Matrix.trace (A * B) - Matrix.trace (B * A) =
      ∑ i : m, ∑ j : n, (A i j * B j i - B j i * A i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    lie_mem_commutatorSubspace (A i j) (B j i)

end CommutatorSubspace

section CyclicEquivalence

/-- Cyclic equivalence on words in `FreeMonoid X`: `u` and `v` are cyclic shifts of one another
when `∃ a b, u = a * b ∧ v = b * a`. -/
def CyclicRel {X : Type*} (u v : FreeMonoid X) : Prop :=
  ∃ a b : FreeMonoid X, u = a * b ∧ v = b * a

theorem cyclicRel_def {X : Type*} (u v : FreeMonoid X) :
    CyclicRel u v = ∃ a b : FreeMonoid X, u = a * b ∧ v = b * a := rfl

theorem cyclicRel_iff {X : Type*} {u v : FreeMonoid X} :
    CyclicRel u v ↔ ∃ a b : FreeMonoid X, u = a * b ∧ v = b * a := Iff.rfl

theorem cyclicRel_length_eq {X : Type*} {u v : FreeMonoid X} (h : CyclicRel u v) :
    u.toList.length = v.toList.length := by
  obtain ⟨a, b, rfl, rfl⟩ := h; simp [FreeMonoid.toList_mul, add_comm]

/-- `CyclicRel` is an equivalence relation on `FreeMonoid X`. -/
theorem cyclicRel_equivalence (X : Type*) : Equivalence (@CyclicRel X) where
  refl u := ⟨1, u, (one_mul u).symm, (mul_one u).symm⟩
  symm := fun ⟨a, b, ha, hb⟩ ↦ ⟨b, a, hb, ha⟩
  trans := by
    rintro u v w ⟨a₁, b₁, rfl, h1⟩ ⟨a₂, b₂, h2, rfl⟩
    have hl : b₁.toList ++ a₁.toList = a₂.toList ++ b₂.toList := by
      simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList (h1.symm.trans h2)
    rcases List.append_eq_append_iff.mp hl with ⟨c, ha₂, ha₁⟩ | ⟨c, hb₁, hb₂⟩
    · refine ⟨FreeMonoid.ofList c, b₂ * b₁, FreeMonoid.ext ?_, FreeMonoid.ext ?_⟩
      · simp [FreeMonoid.toList_mul, ha₁, List.append_assoc]
      · simp [FreeMonoid.toList_mul, ha₂, List.append_assoc]
    · refine ⟨a₁ * a₂, FreeMonoid.ofList c, FreeMonoid.ext ?_, FreeMonoid.ext ?_⟩
      · simp [FreeMonoid.toList_mul, hb₁, List.append_assoc]
      · simp [FreeMonoid.toList_mul, hb₂, List.append_assoc]

/-- Decidability of cyclic word equivalence when `X` has decidable equality. -/
instance instDecidableRelCyclicRel {X : Type*} [DecidableEq X] : DecidableRel (@CyclicRel X) :=
  fun u v ↦ decidable_of_iff
    (∃ k : Fin (u.toList.length + 1), u.toList.drop k ++ u.toList.take k = v.toList)
    ⟨fun ⟨k, hk⟩ ↦ ⟨FreeMonoid.ofList (u.toList.take k), FreeMonoid.ofList (u.toList.drop k),
        FreeMonoid.ext (List.take_append_drop k u.toList).symm, FreeMonoid.ext hk.symm⟩,
     fun ⟨a, b, ha, hb⟩ ↦ by
       refine ⟨⟨a.toList.length, ?_⟩, ?_⟩
       · have hlen := congrArg (List.length ∘ FreeMonoid.toList) ha
         simp only [Function.comp_apply, FreeMonoid.toList_mul, List.length_append] at hlen; omega
       · have ha' := congrArg FreeMonoid.toList ha
         have hb' := congrArg FreeMonoid.toList hb
         simp only [FreeMonoid.toList_mul] at ha' hb'
         dsimp; rw [ha', List.drop_left, List.take_left, ← hb']⟩

private def cyclicSetoid (X : Type*) : Setoid (FreeMonoid X) :=
  ⟨CyclicRel, cyclicRel_equivalence X⟩

/-- The canonical monomial word basis element in `FreeAlgebra R X` for `w : FreeMonoid X`. -/
def freeWord {R X : Type*} [CommSemiring R] (w : FreeMonoid X) : FreeAlgebra R X :=
  (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm (MonoidAlgebra.single w 1)

theorem freeWord_def {R X : Type*} [CommSemiring R] (w : FreeMonoid X) :
    freeWord (R := R) w =
      (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm (MonoidAlgebra.single w 1) := rfl

@[simp]
theorem freeWord_one {R X : Type*} [CommSemiring R] :
    freeWord (R := R) (1 : FreeMonoid X) = 1 :=
  map_one (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm

theorem freeWord_mul {R X : Type*} [CommSemiring R] (u v : FreeMonoid X) :
    freeWord (R := R) (u * v) = freeWord (R := R) u * freeWord (R := R) v := by
  apply equivMonoidAlgebraFreeMonoid.injective; simp [freeWord, MonoidAlgebra.single_mul_single]

theorem freeWord_ofList_cons {R X : Type*} [CommSemiring R] (a : X) (l : List X) :
    freeWord (R := R) (FreeMonoid.ofList (a :: l)) =
      ι R a * freeWord (R := R) (FreeMonoid.ofList l) := by
  have ha : ι R a = freeWord (R := R) (FreeMonoid.of a) := by
    apply equivMonoidAlgebraFreeMonoid.injective
    simp [freeWord, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [ha, ← freeWord_mul]; rfl

theorem coeff_freeWord_eq {R X : Type*} [CommSemiring R] (u w : FreeMonoid X) :
    (equivMonoidAlgebraFreeMonoid (freeWord (R := R) u)).coeff w =
      @ite R (u = w) (Classical.propDecidable _) 1 0 := by
  classical
  simp only [freeWord, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private def cyclicProject (R X : Type*) [CommSemiring R] :
    FreeAlgebra R X →ₗ[R] (Quotient (cyclicSetoid X) →₀ R) where
  toFun f := (equivMonoidAlgebraFreeMonoid f).coeff.mapDomain (Quotient.mk (cyclicSetoid X))
  map_add' f g := by simp [map_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
  map_smul' r f := by simp [map_smul, MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]

private lemma cyclicProject_apply {R X : Type*} [CommSemiring R]
    (f : FreeAlgebra R X) (w : FreeMonoid X) [DecidablePred (CyclicRel · w)] :
    cyclicProject R X f (Quotient.mk (cyclicSetoid X) w) =
      (Finset.filter (fun u ↦ CyclicRel u w)
        (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
        (fun u ↦ (equivMonoidAlgebraFreeMonoid f).coeff u) := by
  classical
  change ((equivMonoidAlgebraFreeMonoid f).coeff.mapDomain (Quotient.mk (cyclicSetoid X)))
    (Quotient.mk (cyclicSetoid X) w) = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  congr 1; ext u; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ eq_comm.trans (Quotient.eq (r := cyclicSetoid X))

private lemma cyclicProject_commutator_eq_zero {R X : Type*} [CommRing R]
    (f g : FreeAlgebra R X) : cyclicProject R X (f * g - g * f) = 0 := by
  let a := equivMonoidAlgebraFreeMonoid f
  let b := equivMonoidAlgebraFreeMonoid g
  have hf : f = a.coeff.sum (fun u r ↦ r • freeWord (R := R) u) := by
    apply equivMonoidAlgebraFreeMonoid.injective
    simp only [a, map_finsuppSum, map_smul, freeWord, AlgEquiv.apply_symm_apply,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.sum_coeff_single]
  have hg : g = b.coeff.sum (fun v s ↦ s • freeWord (R := R) v) := by
    apply equivMonoidAlgebraFreeMonoid.injective
    simp only [b, map_finsuppSum, map_smul, freeWord, AlgEquiv.apply_symm_apply,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.sum_coeff_single]
  conv_lhs => rw [hf, hg]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← freeWord_mul, map_sub, map_sum, map_smul, Finset.smul_sum, smul_smul]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [mul_comm (b.coeff v) (a.coeff u), ← smul_sub]
  have hcyc : Quotient.mk (cyclicSetoid X) (u * v) = Quotient.mk (cyclicSetoid X) (v * u) :=
    Quotient.sound ⟨u, v, rfl, rfl⟩
  have hfw : ∀ w : FreeMonoid X,
      cyclicProject R X (freeWord (R := R) w) = Finsupp.single (Quotient.mk (cyclicSetoid X) w) 1 :=
    fun w ↦ by simp [cyclicProject, freeWord, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  rw [hfw, hfw, hcyc, sub_self, smul_zero]

private theorem mem_commutatorSubspace_iff_cyclicProject {R X : Type*} [CommRing R]
    {f : FreeAlgebra R X} : f ∈ commutatorSubspace R X ↔ cyclicProject R X f = 0 := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem _ h => obtain ⟨a, b, rfl⟩ := h; exact cyclicProject_commutator_eq_zero a b
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r _ _ ha => rw [map_smul, ha, smul_zero]
  · intro hproj
    let g := equivMonoidAlgebraFreeMonoid f
    have hf : f = g.coeff.sum (fun u r ↦ r • freeWord (R := R) u) := by
      apply equivMonoidAlgebraFreeMonoid.injective
      simp only [g, map_finsuppSum, map_smul, freeWord, AlgEquiv.apply_symm_apply,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.sum_coeff_single]
    have hrep : g.coeff.sum (fun u r ↦ r • freeWord (R := R) (Quotient.mk (cyclicSetoid X) u).out) =
        0 := by
      have hsum : (cyclicProject R X f).sum (fun c r ↦ r • freeWord (R := R) c.out) =
          g.coeff.sum (fun u r ↦ r • freeWord (R := R) (Quotient.mk (cyclicSetoid X) u).out) :=
        Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul R _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)
      rw [← hsum, hproj, Finsupp.sum_zero_index]
    have hdiff : f = g.coeff.sum (fun u r ↦ r • (freeWord (R := R) u -
        freeWord (R := R) (Quotient.mk (cyclicSetoid X) u).out)) := by
      rw [← sub_zero f]; conv_lhs => arg 1; rw [hf]
      conv_lhs => arg 2; rw [← hrep]
      simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
    rw [hdiff, Finsupp.sum]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨a, b, ha, hb⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (cyclicSetoid X) u)).symm
    rw [hb, ha, freeWord_mul, freeWord_mul]; exact lie_mem_commutatorSubspace _ _

/-- **Cyclic-class characterization of `[A, A]`**: an element `f : FreeAlgebra R X` lies in
`FreeAlgebra.commutatorSubspace R X` if and only if for every word `w : FreeMonoid X`, the
coefficients of `f` on words cyclically equivalent to `w` sum to `0`. -/
theorem mem_commutatorSubspace_iff {R X : Type*} [CommRing R] [DecidableEq X]
    {f : FreeAlgebra R X} :
    f ∈ commutatorSubspace R X ↔
      ∀ w : FreeMonoid X,
        (Finset.filter (fun u ↦ CyclicRel u w)
          (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
          (fun u ↦ (equivMonoidAlgebraFreeMonoid f).coeff u) = 0 := by
  rw [mem_commutatorSubspace_iff_cyclicProject, Finsupp.ext_iff]
  constructor
  · intro h w; rw [← cyclicProject_apply, h, zero_apply]
  · intro h c; obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    rw [cyclicProject_apply, h w, zero_apply]

end CyclicEquivalence

/-! ### 2. Base-Ring Change and Commutator Descent -/

section BaseChange

variable {R S X : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient base-ring change `FreeAlgebra R X →+* FreeAlgebra S X` induced by a ring
homomorphism `σ : R →+* S`, fixing generators `FreeAlgebra.ι`. -/
def baseChangeRingHom (σ : R →+* S) : FreeAlgebra R X →+* FreeAlgebra S X :=
  (equivMonoidAlgebraFreeMonoid (R := S) (X := X)).symm.toRingHom.comp
    ((MonoidAlgebra.mapRingHom (FreeMonoid X) σ).comp
      (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toRingHom)

theorem baseChangeRingHom_def (σ : R →+* S) :
    baseChangeRingHom (X := X) σ =
      (equivMonoidAlgebraFreeMonoid (R := S) (X := X)).symm.toRingHom.comp
        ((MonoidAlgebra.mapRingHom (FreeMonoid X) σ).comp
          (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toRingHom) := rfl

@[simp]
theorem baseChangeRingHom_ι (σ : R →+* S) (x : X) :
    baseChangeRingHom σ (ι R x) = ι S x := by
  have h1 : equivMonoidAlgebraFreeMonoid (ι R x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : R) :=
    by simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  have h2 : equivMonoidAlgebraFreeMonoid (ι S x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : S) :=
    by simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  change equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapRingHom (FreeMonoid X) σ (equivMonoidAlgebraFreeMonoid (ι R x))) = ι S x
  rw [h1, MonoidAlgebra.mapRingHom_single, map_one, ← h2, AlgEquiv.symm_apply_apply]

@[simp]
theorem baseChangeRingHom_algebraMap (σ : R →+* S) (r : R) :
    baseChangeRingHom (X := X) σ (algebraMap R (FreeAlgebra R X) r) =
      algebraMap S (FreeAlgebra S X) (σ r) := by
  change equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapRingHom (FreeMonoid X) σ
      (equivMonoidAlgebraFreeMonoid (algebraMap R (FreeAlgebra R X) r))) =
    algebraMap S (FreeAlgebra S X) (σ r)
  rw [AlgEquiv.commutes]
  have h1 : algebraMap R (MonoidAlgebra R (FreeMonoid X)) r = MonoidAlgebra.single 1 r := rfl
  have h2 : algebraMap S (MonoidAlgebra S (FreeMonoid X)) (σ r) =
      MonoidAlgebra.single 1 (σ r) := rfl
  rw [h1, MonoidAlgebra.mapRingHom_single, ← h2]
  exact (equivMonoidAlgebraFreeMonoid (R := S) (X := X)).symm.commutes (σ r)

@[simp]
theorem baseChangeRingHom_smul (σ : R →+* S) (r : R) (f : FreeAlgebra R X) :
    baseChangeRingHom σ (r • f) = σ r • baseChangeRingHom σ f := by
  rw [Algebra.smul_def, map_mul, baseChangeRingHom_algebraMap, ← Algebra.smul_def]

@[simp]
theorem coeff_baseChangeRingHom (σ : R →+* S) (f : FreeAlgebra R X) (w : FreeMonoid X) :
    (equivMonoidAlgebraFreeMonoid (baseChangeRingHom σ f)).coeff w =
      σ ((equivMonoidAlgebraFreeMonoid f).coeff w) := by
  change (equivMonoidAlgebraFreeMonoid (equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapRingHom (FreeMonoid X) σ (equivMonoidAlgebraFreeMonoid f)))).coeff w = _
  rw [AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_mapRingHom]

@[simp]
theorem baseChangeRingHom_comp {T : Type*} [CommSemiring T] (τ : S →+* T) (σ : R →+* S)
    (f : FreeAlgebra R X) :
    baseChangeRingHom τ (baseChangeRingHom σ f) = baseChangeRingHom (τ.comp σ) f := by
  apply equivMonoidAlgebraFreeMonoid.injective; ext w; simp

@[simp]
theorem algebraMapInv_baseChangeRingHom (σ : R →+* S) (f : FreeAlgebra R X) :
    algebraMapInv (baseChangeRingHom σ f) = σ (algebraMapInv f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [algebraMapInv]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

/-- Left Fox derivatives commute with coefficient base-ring change `baseChangeRingHom σ`. -/
theorem leftFoxDeriv_baseChangeRingHom [DecidableEq X] (σ : R →+* S) (i : X)
    (f : FreeAlgebra R X) :
    leftFoxDeriv S i (baseChangeRingHom σ f) = baseChangeRingHom σ (leftFoxDeriv R i f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp only [baseChangeRingHom_ι, leftFoxDeriv_ι]; split_ifs <;> simp
  | mul a b ha hb =>
    simp only [map_mul, leftFoxDeriv_mul, baseChangeRingHom_algebraMap,
      algebraMapInv_baseChangeRingHom, map_add, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

end BaseChange

section BaseChangeCommutator

variable {R S X : Type*} [CommRing R] [CommRing S]

theorem baseChangeRingHom_mem_commutatorSubspace (σ : R →+* S) {f : FreeAlgebra R X}
    (hf : f ∈ commutatorSubspace R X) :
    baseChangeRingHom σ f ∈ commutatorSubspace S X := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, b, rfl⟩ := h; rw [map_sub, map_mul, map_mul]; exact lie_mem_commutatorSubspace _ _
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [baseChangeRingHom_smul]; exact Submodule.smul_mem _ (σ r) ha

/-- **Base-change descent**: for any injective ring homomorphism `σ : R →+* S`, if
`baseChangeRingHom σ f ∈ commutatorSubspace S X`, then `f ∈ commutatorSubspace R X`. -/
theorem mem_commutatorSubspace_of_baseChangeRingHom {σ : R →+* S} (hσ : Function.Injective σ)
    {f : FreeAlgebra R X} (hf : baseChangeRingHom σ f ∈ commutatorSubspace S X) :
    f ∈ commutatorSubspace R X := by
  classical
  rw [mem_commutatorSubspace_iff] at hf ⊢
  intro w; have hw := hf w
  have hsub : Finset.filter (fun u ↦ CyclicRel u w)
      (equivMonoidAlgebraFreeMonoid (baseChangeRingHom σ f)).coeff.support ⊆
      Finset.filter (fun u ↦ CyclicRel u w) (equivMonoidAlgebraFreeMonoid f).coeff.support := by
    intro u hu
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, coeff_baseChangeRingHom] at hu ⊢
    exact ⟨fun h0 ↦ hu.1 (h0 ▸ σ.map_zero), hu.2⟩
  have hsum_congr : (Finset.filter (fun u ↦ CyclicRel u w)
        (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
        (fun u ↦ σ ((equivMonoidAlgebraFreeMonoid f).coeff u)) =
      (Finset.filter (fun u ↦ CyclicRel u w)
        (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
        (fun u ↦ (equivMonoidAlgebraFreeMonoid (baseChangeRingHom σ f)).coeff u) :=
    Finset.sum_congr rfl fun u _ ↦ (coeff_baseChangeRingHom σ f u).symm
  have hsum : (Finset.filter (fun u ↦ CyclicRel u w)
      (equivMonoidAlgebraFreeMonoid (baseChangeRingHom σ f)).coeff.support).sum
        (fun u ↦ (equivMonoidAlgebraFreeMonoid (baseChangeRingHom σ f)).coeff u) =
      σ ((Finset.filter (fun u ↦ CyclicRel u w)
        (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
        (fun u ↦ (equivMonoidAlgebraFreeMonoid f).coeff u)) := by
    rw [map_sum, hsum_congr]
    refine Finset.sum_subset (M := S) hsub fun u hu hnot ↦ ?_
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, coeff_baseChangeRingHom] at hu hnot ⊢
    exact by_contra fun hne ↦ hnot ⟨hne, hu.2⟩
  rw [hsum] at hw; exact hσ (hw.trans σ.map_zero.symm)

theorem baseChangeRingHom_mem_commutatorSubspace_iff {σ : R →+* S} (hσ : Function.Injective σ)
    {f : FreeAlgebra R X} :
    baseChangeRingHom σ f ∈ commutatorSubspace S X ↔ f ∈ commutatorSubspace R X :=
  ⟨mem_commutatorSubspace_of_baseChangeRingHom hσ, baseChangeRingHom_mem_commutatorSubspace σ⟩

end BaseChangeCommutator

/-! ### 3. Non-Commutator Witnesses -/

section NonCommutatorWitnesses

/-- A difference `c • freeWord w₁ - c • freeWord w₂` with `c ≠ 0` and `¬ CyclicRel w₂ w₁` does not
lie in `commutatorSubspace R X`. -/
theorem coeff_freeWord_diff_not_mem {R X : Type*} [CommRing R] {w₁ w₂ : FreeMonoid X}
    (hne : w₁ ≠ w₂) (hnot : ¬ CyclicRel w₂ w₁) {f : FreeAlgebra R X} {c : R} (hc : c ≠ 0)
    (hf : f = c • freeWord (R := R) w₁ - c • freeWord (R := R) w₂) :
    f ∉ commutatorSubspace R X := by
  classical
  intro hmem; rw [mem_commutatorSubspace_iff] at hmem
  have hcoeff : ∀ u : FreeMonoid X,
      (equivMonoidAlgebraFreeMonoid f).coeff u =
        (if u = w₁ then c else 0) - (if u = w₂ then c else 0) := fun u ↦ by
    rw [hf, map_sub, map_smul, map_smul, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_smul, sub_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, coeff_freeWord_eq, coeff_freeWord_eq, smul_eq_mul, smul_eq_mul]
    rw [eq_comm (a := w₁) (b := u), eq_comm (a := w₂) (b := u)]
    by_cases h1 : u = w₁ <;> by_cases h2 : u = w₂ <;> simp [h1, h2]
  have hw1_mem : w₁ ∈ Finset.filter (fun u ↦ CyclicRel u w₁)
      (equivMonoidAlgebraFreeMonoid f).coeff.support := by
    rw [Finset.mem_filter, Finsupp.mem_support_iff, hcoeff w₁, ite_eq_left rfl,
      ite_eq_right hne, sub_zero]
    exact ⟨hc, (cyclicRel_equivalence X).refl w₁⟩
  have hsum : (Finset.filter (fun u ↦ CyclicRel u w₁)
      (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
        (fun u ↦ (equivMonoidAlgebraFreeMonoid f).coeff u) = c := by
    rw [Finset.sum_eq_single w₁]
    · rw [hcoeff w₁, ite_eq_left rfl, ite_eq_right hne, sub_zero]
    · intro u hu hne1
      have hu2 : u ≠ w₂ := fun h ↦ hnot (h ▸ (Finset.mem_filter.mp hu).2)
      rw [hcoeff u, ite_eq_right hne1, ite_eq_right hu2, sub_zero]
    · intro hnot1; exact False.elim (hnot1 hw1_mem)
  exact hc (hsum.symm.trans (hmem w₁))

/-- For any commutative ring `R`, any `x₀, x₁ : X`, and `c ≠ 0 : R`, `c • (ι R x₀ * ι R x₁)`
does not lie in `commutatorSubspace R X`. -/
theorem ι_mul_ι_not_mem_commutatorSubspace {R X : Type*} [CommRing R]
    (x₀ x₁ : X) {c : R} (hc : c ≠ 0) :
    c • (ι R x₀ * ι R x₁) ∉ commutatorSubspace R X := by
  classical
  intro hmem; rw [mem_commutatorSubspace_iff] at hmem
  let w : FreeMonoid X := FreeMonoid.ofList [x₀, x₁]
  have hprod : c • (ι R x₀ * ι R x₁) = c • freeWord (R := R) w := by
    rw [freeWord_ofList_cons, freeWord_ofList_cons,
      show FreeMonoid.ofList ([] : List X) = 1 from rfl, freeWord_one, mul_one]
  have hcoeff : ∀ u : FreeMonoid X,
      (equivMonoidAlgebraFreeMonoid (c • (ι R x₀ * ι R x₁))).coeff u =
        if u = w then c else 0 := fun u ↦ by
    rw [hprod, map_smul, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      coeff_freeWord_eq, smul_eq_mul, eq_comm (a := w) (b := u)]
    by_cases h : u = w <;> simp [h]
  have hw_mem : w ∈ Finset.filter (fun u ↦ CyclicRel u w)
      (equivMonoidAlgebraFreeMonoid (c • (ι R x₀ * ι R x₁))).coeff.support := by
    rw [Finset.mem_filter, Finsupp.mem_support_iff, hcoeff w, ite_eq_left rfl]
    exact ⟨hc, (cyclicRel_equivalence X).refl w⟩
  have hsum : (Finset.filter (fun u ↦ CyclicRel u w)
      (equivMonoidAlgebraFreeMonoid (c • (ι R x₀ * ι R x₁))).coeff.support).sum
        (fun u ↦ (equivMonoidAlgebraFreeMonoid (c • (ι R x₀ * ι R x₁))).coeff u) = c := by
    rw [Finset.sum_eq_single w]
    · rw [hcoeff w, ite_eq_left rfl]
    · intro u _ hu; rw [hcoeff u, ite_eq_right hu]
    · intro hnot; exact False.elim (hnot hw_mem)
  exact hc (hsum.symm.trans (hmem w))

theorem not_cyclicRel_triple {X : Type*} {x₀ x₁ x₂ : X}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    ¬ CyclicRel (FreeMonoid.ofList [x₀, x₂, x₁]) (FreeMonoid.ofList [x₀, x₁, x₂]) := by
  rintro ⟨a, b, ha, hb⟩
  have ha' := congrArg FreeMonoid.toList ha
  have hb' := congrArg FreeMonoid.toList hb
  simp only [FreeMonoid.toList_mul] at ha' hb'
  rcases ha_list : a.toList with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, a_rest⟩⟩⟩
  · simp only [ha_list, List.nil_append, List.append_nil] at ha' hb'
    rw [← ha'] at hb'; simp [h12] at hb'
  · simp only [ha_list, List.cons_append, List.nil_append, List.cons.injEq] at ha'
    have hbl : b.toList = [x₂, x₁] := ha'.2.symm
    rw [ha_list, hbl] at hb'; simp [h02] at hb'
  · simp only [ha_list, List.cons_append, List.cons.injEq] at ha'
    have hbl : b.toList = [x₁] := ha'.2.2.symm
    rw [ha_list, hbl] at hb'; simp [h01] at hb'
  · have hlen := congrArg List.length ha'
    simp only [ha_list, List.length_cons, List.length_nil, List.length_append] at hlen
    have h0a : a_rest = [] := List.length_eq_zero_iff.mp (by omega)
    have h0b : b.toList = [] := List.length_eq_zero_iff.mp (by omega)
    rw [ha_list, h0a, h0b, List.append_nil] at ha'
    rw [ha_list, h0a, h0b, List.nil_append, ← ha'] at hb'
    simp [h12] at hb'

/-- **Non-commutator witness**: for pairwise distinct `x₀, x₁, x₂ : X` and `c ≠ 0 : R`,
`c • (ι R x₀ * (ι R x₁ * ι R x₂ - ι R x₂ * ι R x₁))` does not lie in `commutatorSubspace R X`. -/
theorem mul_commutator_not_mem_commutatorSubspace {R X : Type*} [CommRing R]
    {x₀ x₁ x₂ : X} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    {c : R} (hc : c ≠ 0) :
    c • (ι R x₀ * (ι R x₁ * ι R x₂ - ι R x₂ * ι R x₁)) ∉ commutatorSubspace R X := by
  let w₁ : FreeMonoid X := FreeMonoid.ofList [x₀, x₁, x₂]
  let w₂ : FreeMonoid X := FreeMonoid.ofList [x₀, x₂, x₁]
  have hw1 : ι R x₀ * (ι R x₁ * ι R x₂) = freeWord (R := R) w₁ := by
    rw [freeWord_ofList_cons, freeWord_ofList_cons, freeWord_ofList_cons,
      show FreeMonoid.ofList ([] : List X) = 1 from rfl, freeWord_one, mul_one]
  have hw2 : ι R x₀ * (ι R x₂ * ι R x₁) = freeWord (R := R) w₂ := by
    rw [freeWord_ofList_cons, freeWord_ofList_cons, freeWord_ofList_cons,
      show FreeMonoid.ofList ([] : List X) = 1 from rfl, freeWord_one, mul_one]
  have hne_w : w₁ ≠ w₂ := fun h ↦ by
    have := congrArg FreeMonoid.toList h; simp [w₁, w₂, h12] at this
  exact coeff_freeWord_diff_not_mem hne_w (not_cyclicRel_triple h01 h02 h12) hc
    (by rw [mul_sub, hw1, hw2, smul_sub])

end NonCommutatorWitnesses

/-! ### 4. Word-Length Grading, Projections, and Word-Tail Ideals -/

section WordGrading

/-- The degree-`d` homogeneous word-length submodule of `FreeAlgebra R X`. -/
def wordGrade (R X : Type*) [CommSemiring R] (d : ℕ) : Submodule R (FreeAlgebra R X) where
  carrier := { f | ∀ w : FreeMonoid X, w.toList.length ≠ d →
    (equivMonoidAlgebraFreeMonoid f).coeff w = 0 }
  zero_mem' w _ := by simp
  add_mem' ha hb w hw := by simp [ha w hw, hb w hw]
  smul_mem' r f hf w hw := by
    simp only [map_smul, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hf w hw, mul_zero]

theorem wordGrade_def (R X : Type*) [CommSemiring R] (d : ℕ) :
    (wordGrade R X d : Set (FreeAlgebra R X)) =
      { f | ∀ w : FreeMonoid X, w.toList.length ≠ d →
        (equivMonoidAlgebraFreeMonoid f).coeff w = 0 } := rfl

@[simp]
theorem mem_wordGrade_iff {R X : Type*} [CommSemiring R] {d : ℕ} {f : FreeAlgebra R X} :
    f ∈ wordGrade R X d ↔
      ∀ w : FreeMonoid X, w.toList.length ≠ d → (equivMonoidAlgebraFreeMonoid f).coeff w = 0 :=
  Iff.rfl

theorem freeWord_mem_wordGrade {R X : Type*} [CommSemiring R] (w : FreeMonoid X) :
    freeWord (R := R) w ∈ wordGrade R X w.toList.length := by
  classical
  intro v hv
  simp only [freeWord, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact False.elim (hv (h ▸ rfl))
  · rfl

theorem ι_mem_wordGrade_one {R X : Type*} [CommSemiring R] (x : X) :
    ι R x ∈ wordGrade R X 1 := by
  have h : ι R x = freeWord (R := R) (FreeMonoid.of x) := by
    apply equivMonoidAlgebraFreeMonoid.injective
    simp [freeWord, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [h]; exact freeWord_mem_wordGrade (FreeMonoid.of x)

theorem mul_mem_wordGrade {R X : Type*} [CommSemiring R] {m n : ℕ}
    {f g : FreeAlgebra R X} (hf : f ∈ wordGrade R X m) (hg : g ∈ wordGrade R X n) :
    f * g ∈ wordGrade R X (m + n) := by
  classical
  intro w hw; by_contra hne
  have hmem := Finsupp.mem_support_iff.mpr hne; rw [map_mul] at hmem
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hmem)
  have hum : u.toList.length = m := by_contra fun hm ↦ Finsupp.mem_support_iff.mp hu (hf u hm)
  have hvn : v.toList.length = n := by_contra fun hn ↦ Finsupp.mem_support_iff.mp hv (hg v hn)
  exact hw (by simp [FreeMonoid.toList_mul, hum, hvn])

/-- Linear projection onto the degree-`d` homogeneous word-length piece of `FreeAlgebra R X`. -/
def wordProj (R X : Type*) [CommSemiring R] (d : ℕ) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X where
  toFun f := (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm
    (MonoidAlgebra.ofCoeff ((equivMonoidAlgebraFreeMonoid f).coeff.filter
      (fun w : FreeMonoid X ↦ w.toList.length = d)))
  map_add' f g := by
    apply equivMonoidAlgebraFreeMonoid.injective; ext w; simp [Finsupp.filter_apply]
  map_smul' r f := by
    apply equivMonoidAlgebraFreeMonoid.injective; ext w; simp [Finsupp.filter_apply]

@[simp]
theorem coeff_wordProj {R X : Type*} [CommSemiring R] (d : ℕ) (f : FreeAlgebra R X)
    (w : FreeMonoid X) :
    (equivMonoidAlgebraFreeMonoid (wordProj R X d f)).coeff w =
      if w.toList.length = d then (equivMonoidAlgebraFreeMonoid f).coeff w else 0 := by
  rw [wordProj, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply,
    MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

theorem wordProj_eq_self_of_mem {R X : Type*} [CommSemiring R] {d : ℕ}
    {f : FreeAlgebra R X} (hf : f ∈ wordGrade R X d) : wordProj R X d f = f := by
  apply equivMonoidAlgebraFreeMonoid.injective; ext w
  rw [coeff_wordProj]; split_ifs with hw
  · rfl
  · exact (hf w hw).symm

theorem wordProj_eq_zero_of_mem_ne {R X : Type*} [CommSemiring R] {d e : ℕ}
    {f : FreeAlgebra R X} (hf : f ∈ wordGrade R X e) (hne : e ≠ d) :
    wordProj R X d f = 0 := by
  apply equivMonoidAlgebraFreeMonoid.injective; ext w
  rw [coeff_wordProj, map_zero, MonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hw
  · exact hf w (hw ▸ hne.symm)
  · rfl

theorem wordProj_baseChangeRingHom {R S X : Type*} [CommSemiring R] [CommSemiring S]
    (σ : R →+* S) (d : ℕ) (f : FreeAlgebra R X) :
    wordProj S X d (baseChangeRingHom σ f) = baseChangeRingHom σ (wordProj R X d f) := by
  apply equivMonoidAlgebraFreeMonoid.injective; ext w
  simp only [coeff_wordProj, coeff_baseChangeRingHom]; split_ifs <;> simp

theorem wordProj_commutatorSubspace {R X : Type*} [CommRing R] (d : ℕ)
    {f : FreeAlgebra R X} (hf : f ∈ commutatorSubspace R X) :
    wordProj R X d f ∈ commutatorSubspace R X := by
  classical
  rw [mem_commutatorSubspace_iff] at hf ⊢
  intro w; by_cases hw : w.toList.length = d
  · have hsub : Finset.filter (fun u ↦ CyclicRel u w)
        (equivMonoidAlgebraFreeMonoid (wordProj R X d f)).coeff.support =
        Finset.filter (fun u ↦ CyclicRel u w) (equivMonoidAlgebraFreeMonoid f).coeff.support := by
      ext u; simp only [Finset.mem_filter, Finsupp.mem_support_iff, coeff_wordProj]
      constructor
      · rintro ⟨hu, hcyc⟩
        split_ifs at hu with hlen
        · exact ⟨hu, hcyc⟩
        · exact False.elim (hu rfl)
      · rintro ⟨hu, hcyc⟩
        rw [ite_eq_left ((cyclicRel_length_eq hcyc).trans hw)]; exact ⟨hu, hcyc⟩
    rw [hsub]
    calc (Finset.filter (fun u ↦ CyclicRel u w)
          (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
          (fun u ↦ (equivMonoidAlgebraFreeMonoid (wordProj R X d f)).coeff u)
      _ = (Finset.filter (fun u ↦ CyclicRel u w)
            (equivMonoidAlgebraFreeMonoid f).coeff.support).sum
            (fun u ↦ (equivMonoidAlgebraFreeMonoid f).coeff u) :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [coeff_wordProj, ite_eq_left
              ((cyclicRel_length_eq (Finset.mem_filter.mp hu).2).trans hw)]
      _ = 0 := hf w
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [coeff_wordProj, ite_eq_right
      (fun heq ↦ hw ((cyclicRel_length_eq (Finset.mem_filter.mp hu).2).symm.trans heq))]

theorem coeff_leftFoxDeriv {R X : Type*} [CommSemiring R] [DecidableEq X] (i : X)
    (f : FreeAlgebra R X) (w : FreeMonoid X) :
    (equivMonoidAlgebraFreeMonoid (leftFoxDeriv R i f)).coeff w =
      (equivMonoidAlgebraFreeMonoid f).coeff (w * FreeMonoid.of i) := by
  classical
  let g := equivMonoidAlgebraFreeMonoid (R := R) (X := X) f
  have hf : f = equivMonoidAlgebraFreeMonoid.symm g :=
    (equivMonoidAlgebraFreeMonoid.symm_apply_apply f).symm
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  induction g using MonoidAlgebra.induction_on with
  | of v =>
    change (equivMonoidAlgebraFreeMonoid (leftFoxDeriv R i (freeWord v))).coeff w =
      (equivMonoidAlgebraFreeMonoid (freeWord v)).coeff (w * FreeMonoid.of i)
    rcases hrev : v.toList.reverse with _ | ⟨j, rest⟩
    · have hv : v = 1 := FreeMonoid.ext (List.reverse_eq_nil_iff.mp hrev)
      subst hv
      have hne : (1 : FreeMonoid X) ≠ w * FreeMonoid.of i := fun h ↦ by
        have := congrArg (List.length ∘ FreeMonoid.toList) h
        simp [FreeMonoid.toList_mul, FreeMonoid.toList_one] at this
      rw [freeWord_one, leftFoxDeriv_one, map_zero, MonoidAlgebra.coeff_zero,
        zero_apply, ← freeWord_one (R := R), coeff_freeWord_eq, ite_eq_right hne]
    · have hlist : v.toList = rest.reverse ++ [j] := by simpa using congrArg List.reverse hrev
      have hv_eq : freeWord (R := R) v =
          freeWord (R := R) (FreeMonoid.ofList rest.reverse) * ι R j := by
        have hj : ι R j = freeWord (R := R) (FreeMonoid.of j) := by
          apply equivMonoidAlgebraFreeMonoid.injective
          simp [freeWord, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
        rw [hj, ← freeWord_mul]; congr 1
        exact FreeMonoid.ext (by simp [FreeMonoid.toList_mul, hlist])
      have hiff : v = w * FreeMonoid.of i ↔ FreeMonoid.ofList rest.reverse = w ∧ i = j := by
        rw [FreeMonoid.ext_iff, hlist, FreeMonoid.toList_mul, FreeMonoid.toList_of]
        constructor
        · intro h; have hrev' := congrArg List.reverse h
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons.injEq] at hrev'
          exact ⟨FreeMonoid.ext (by simpa using congrArg List.reverse hrev'.2), hrev'.1.symm⟩
        · rintro ⟨h1, rfl⟩; simp [← h1]
      conv_lhs => rw [hv_eq, leftFoxDeriv_mul_ι]
      split_ifs with hij
      · rw [coeff_freeWord_eq, coeff_freeWord_eq]
        by_cases h1 : FreeMonoid.ofList rest.reverse = w
        · simp [h1, hiff.mpr ⟨h1, hij⟩]
        · simp [h1, mt (fun h ↦ (hiff.mp h).1) h1]
      · rw [map_zero, MonoidAlgebra.coeff_zero, zero_apply, coeff_freeWord_eq,
          ite_eq_right (fun h ↦ hij (hiff.mp h).2)]
  | add a b ha hb =>
    simp only [map_add, MonoidAlgebra.coeff_add, add_apply] at ha hb ⊢
    rw [ha, hb]
  | smul r a ha =>
    simp only [map_smul, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at ha ⊢
    rw [ha]

/-- Left Fox derivatives shift word-length projections down by `1`. -/
theorem wordProj_leftFoxDeriv {R X : Type*} [CommSemiring R] [DecidableEq X]
    (i : X) (d : ℕ) (f : FreeAlgebra R X) :
    wordProj R X d (leftFoxDeriv R i f) = leftFoxDeriv R i (wordProj R X (d + 1) f) := by
  apply equivMonoidAlgebraFreeMonoid.injective; ext w
  simp only [coeff_wordProj, coeff_leftFoxDeriv]
  rw [show (w * FreeMonoid.of i).toList.length = w.toList.length + 1 by
    simp [FreeMonoid.toList_mul]]
  by_cases h1 : w.toList.length = d <;> simp [h1]

/-- Two-sided ideal of elements of `FreeAlgebra R X` supported on words of length `≥ d`. -/
def wordGeIdeal (R X : Type*) [CommSemiring R] (d : ℕ) : Ideal (FreeAlgebra R X) where
  carrier := { f | ∀ w : FreeMonoid X, w.toList.length < d →
    (equivMonoidAlgebraFreeMonoid f).coeff w = 0 }
  zero_mem' w _ := by simp
  add_mem' ha hb w hw := by simp [ha w hw, hb w hw]
  smul_mem' a x hx w hw := by
    classical
    by_contra hne
    have hmem := Finsupp.mem_support_iff.mpr hne
    rw [smul_eq_mul, map_mul] at hmem
    obtain ⟨u, _, v, hv, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hmem)
    have hvn : d ≤ v.toList.length :=
      by_contra fun hlt ↦ Finsupp.mem_support_iff.mp hv (hx v (not_le.mp hlt))
    rw [FreeMonoid.toList_mul, List.length_append] at hw; omega

theorem wordGeIdeal_def (R X : Type*) [CommSemiring R] (d : ℕ) :
    (wordGeIdeal R X d : Set (FreeAlgebra R X)) =
      { f | ∀ w : FreeMonoid X, w.toList.length < d →
        (equivMonoidAlgebraFreeMonoid f).coeff w = 0 } := rfl

@[simp]
theorem mem_wordGeIdeal_iff {R X : Type*} [CommSemiring R] {d : ℕ} {f : FreeAlgebra R X} :
    f ∈ wordGeIdeal R X d ↔
      ∀ w : FreeMonoid X, w.toList.length < d → (equivMonoidAlgebraFreeMonoid f).coeff w = 0 :=
  Iff.rfl

theorem wordGeIdeal_antitone {R X : Type*} [CommSemiring R] : Antitone (wordGeIdeal R X) :=
  fun _ _ hmn _ hx w hw ↦ hx w (lt_of_lt_of_le hw hmn)

theorem mul_mem_wordGeIdeal {R X : Type*} [CommSemiring R] {m n : ℕ}
    {f g : FreeAlgebra R X} (hf : f ∈ wordGeIdeal R X m) (hg : g ∈ wordGeIdeal R X n) :
    f * g ∈ wordGeIdeal R X (m + n) := by
  classical
  intro w hw; by_contra hne
  have hmem := Finsupp.mem_support_iff.mpr hne; rw [map_mul] at hmem
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hmem)
  have hum : m ≤ u.toList.length :=
    by_contra fun hlt ↦ Finsupp.mem_support_iff.mp hu (hf u (not_le.mp hlt))
  have hvn : n ≤ v.toList.length :=
    by_contra fun hlt ↦ Finsupp.mem_support_iff.mp hv (hg v (not_le.mp hlt))
  rw [FreeMonoid.toList_mul, List.length_append] at hw; omega

theorem mul_mem_wordGeIdeal_right {R X : Type*} [CommSemiring R] {d : ℕ}
    {f : FreeAlgebra R X} (hf : f ∈ wordGeIdeal R X d) (g : FreeAlgebra R X) :
    f * g ∈ wordGeIdeal R X d := by
  rw [show d = d + 0 from rfl]
  exact mul_mem_wordGeIdeal hf (fun _ hw ↦ False.elim (Nat.not_lt_zero _ hw))

theorem wordProj_eq_zero_of_mem_wordGeIdeal {R X : Type*} [CommSemiring R]
    {d n : ℕ} (hdn : d < n) {f : FreeAlgebra R X} (hf : f ∈ wordGeIdeal R X n) :
    wordProj R X d f = 0 := by
  apply equivMonoidAlgebraFreeMonoid.injective; ext w
  rw [coeff_wordProj, map_zero, MonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hw
  · exact hf w (hw ▸ hdn)
  · rfl

theorem algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one {R X : Type*} [CommRing R]
    {f : FreeAlgebra R X} : algebraMapInv f = 0 ↔ f ∈ wordGeIdeal R X 1 := by
  have h0 : algebraMapInv f = (equivMonoidAlgebraFreeMonoid f).coeff (1 : FreeMonoid X) := by
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      have h1 : algebraMap R (MonoidAlgebra R (FreeMonoid X)) r = MonoidAlgebra.single 1 r := rfl
      rw [AlgHom.commutes, AlgEquiv.commutes, h1]
      simp [MonoidAlgebra.coeff_single]
    | grade1 x =>
      classical
      have hx : equivMonoidAlgebraFreeMonoid (ι R x) =
          MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
        simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
      rw [algebraMapInv, lift_ι_apply, Pi.zero_apply, hx, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (FreeMonoid.one_ne_of x)]
    | mul a b ha hb =>
      classical
      rw [map_mul, ha, hb, map_mul, MonoidAlgebra.coeff_mul, Finsupp.sum,
        Finset.sum_eq_single (1 : FreeMonoid X)]
      · rw [Finsupp.sum, Finset.sum_eq_single (1 : FreeMonoid X)]
        · simp
        · intro v _ hv
          have hne : (1 : FreeMonoid X) * v ≠ 1 := fun h ↦ hv (by simpa using h)
          rw [ite_eq_right hne]
        · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
      · intro u _ hu; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hne : u * v ≠ 1 := fun h ↦ by
          have hl := congrArg (List.length ∘ FreeMonoid.toList) h
          simp only [Function.comp_apply, FreeMonoid.toList_mul, FreeMonoid.toList_one,
            List.length_append, List.length_nil] at hl
          exact hu (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
        rw [ite_eq_right hne]
      · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
    | add a b ha hb => simp [map_add, ha, hb]
  rw [h0]; refine ⟨fun h w hw ↦ ?_, fun h ↦ h 1 (by simp)⟩
  rwa [FreeMonoid.ext (List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hw))]

theorem sum_wordProj_mem_wordGeIdeal {R X : Type*} [CommRing R] (k : ℕ)
    (f : FreeAlgebra R X) : f - ∑ d ∈ Finset.range k, wordProj R X d f ∈ wordGeIdeal R X k := by
  intro w hw
  rw [map_sub, map_sum, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sum, sub_apply]
  have hcoe : (∑ d ∈ Finset.range k,
      (equivMonoidAlgebraFreeMonoid (wordProj R X d f)).coeff) w =
      ∑ d ∈ Finset.range k, (equivMonoidAlgebraFreeMonoid (wordProj R X d f)).coeff w := by
    induction (Finset.range k) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
  rw [hcoe]
  have hsum : (∑ d ∈ Finset.range k,
      (equivMonoidAlgebraFreeMonoid (wordProj R X d f)).coeff w) =
      (equivMonoidAlgebraFreeMonoid f).coeff w := by
    rw [Finset.sum_eq_single w.toList.length]
    · rw [coeff_wordProj, ite_eq_left rfl]
    · intro d _ hd; rw [coeff_wordProj, ite_eq_right hd.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hw))
  rw [hsum, sub_self]

theorem wordProj_sub_sum_wordProj_mem {R X : Type*} [CommRing R] (k : ℕ)
    (f : FreeAlgebra R X) :
    wordProj R X k f = wordProj R X k (f - ∑ d ∈ Finset.range k, wordProj R X d f) := by
  rw [map_sub, map_sum]
  have hzero : (∑ d ∈ Finset.range k, wordProj R X k (wordProj R X d f)) = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    apply equivMonoidAlgebraFreeMonoid.injective; ext w
    simp only [coeff_wordProj, map_zero, MonoidAlgebra.coeff_zero, zero_apply]
    split_ifs with h1 h2
    · exact False.elim ((Finset.mem_range.mp hd).ne (h2.symm.trans h1))
    · rfl
    · rfl
  rw [hzero, sub_zero]

end WordGrading

end FreeAlgebra

namespace FreeLieAlgebra

section WordGradingCompat

theorem toFreeAlgebra_word_mem_wordGrade {R X : Type*} [CommRing R] (w : FreeMagma X) :
    toFreeAlgebra R X (TauCeti.FreeLieAlgebra.word R w) ∈
      FreeAlgebra.wordGrade R X w.length := by
  induction w with
  | ih1 s =>
    simpa [TauCeti.FreeLieAlgebra.word_of, FreeMagma.length.eq_1, toFreeAlgebra_of] using
      FreeAlgebra.ι_mem_wordGrade_one s
  | ih2 u v hu hv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, toFreeAlgebra_lie,
      show (u * v).length = u.length + v.length from rfl]
    exact Submodule.sub_mem _ (FreeAlgebra.mul_mem_wordGrade hu hv)
      (add_comm v.length u.length ▸ FreeAlgebra.mul_mem_wordGrade hv hu)

theorem toFreeAlgebra_mem_wordGrade {R X : Type*} [CommRing R] {d : ℕ}
    {u : FreeLieAlgebra R X} (hu : u ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d) :
    toFreeAlgebra R X u ∈ FreeAlgebra.wordGrade R X d := by
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ h => obtain ⟨w, hw, rfl⟩ := h; exact hw ▸ toFreeAlgebra_word_mem_wordGrade w
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- `FreeAlgebra.wordProj R X d` commutes with `toFreeAlgebra R X` and the homogeneous
decomposition of `FreeLieAlgebra R X`. -/
theorem wordProj_toFreeAlgebra {R X : Type*} [CommRing R] (d : ℕ)
    (u : FreeLieAlgebra R X) :
    FreeAlgebra.wordProj R X d (toFreeAlgebra R X u) =
      toFreeAlgebra R X
        (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u d :
          FreeLieAlgebra R X) := by
  classical
  have hdec := DirectSum.sum_support_decompose
    (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u
  have h1 : toFreeAlgebra R X u =
      ∑ i ∈ (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u).support,
        toFreeAlgebra R X
          ((DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u i :
            TauCeti.FreeLieAlgebra.homogeneousSubmodule R X i) : FreeLieAlgebra R X) := by
    conv_lhs => rw [← hdec]
    exact map_sum (toFreeAlgebra R X) _ _
  rw [h1, map_sum (FreeAlgebra.wordProj R X d)]
  by_cases hd :
      d ∈ (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u).support
  · rw [Finset.sum_eq_single d]
    · exact FreeAlgebra.wordProj_eq_self_of_mem
        (toFreeAlgebra_mem_wordGrade
          (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u d).property)
    · intro e _ hed
      exact FreeAlgebra.wordProj_eq_zero_of_mem_ne
        (toFreeAlgebra_mem_wordGrade
          (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u e).property) hed
    · intro hnot; exact False.elim (hnot hd)
  · rw [Finset.sum_eq_zero]
    · have h0 : (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u d :
          FreeLieAlgebra R X) = 0 := by
        have hd0 := DFinsupp.notMem_support_iff.mp (show d ∉
          (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u).support
          from hd)
        exact congrArg Subtype.val hd0
      rw [h0, map_zero]
    · intro e he
      exact FreeAlgebra.wordProj_eq_zero_of_mem_ne
        (toFreeAlgebra_mem_wordGrade
          (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u e).property)
        (fun h ↦ hd (h ▸ he))

/-- Elements of `tailSubmodule R X k` map into `FreeAlgebra.wordGeIdeal R X (k + 1)`. -/
theorem toFreeAlgebra_mem_wordGeIdeal {R X : Type*} [CommRing R] {k : ℕ}
    {u : FreeLieAlgebra R X} (hu : u ∈ tailSubmodule R X k) :
    toFreeAlgebra R X u ∈ FreeAlgebra.wordGeIdeal R X (k + 1) := by
  classical
  rw [mem_tailSubmodule_iff] at hu
  rw [← DirectSum.sum_support_decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) u,
    map_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hgt : k < d := by_contra fun hle ↦
    DFinsupp.mem_support_iff.mp hd (Subtype.ext (hu d (not_lt.mp hle)))
  exact FreeAlgebra.wordGeIdeal_antitone hgt
    (fun w hw ↦ toFreeAlgebra_mem_wordGrade (DirectSum.decompose _ u d).property w hw.ne)

end WordGradingCompat

end FreeLieAlgebra

end
