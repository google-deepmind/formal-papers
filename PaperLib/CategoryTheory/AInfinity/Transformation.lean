module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Transformation
public import TauCeti.CategoryTheory.AInfinity.Functor.Basic

import TauCeti.CategoryTheory.Graded.WordPathCochain

/-!
# Path-Compatible Twisted Coderivations and Reduced Natural Transformations

Let `ℬ` and `𝒞` be nonunital `A∞` categories over a commutative ring `R`, and let `ℱ 𝒢 : ℬ ⟶ 𝒞`
be parallel `A∞` functors sharing an equality of object maps `hobj : ℱ.obj = 𝒢.obj`. After
transporting `𝒢.toAInfinityHom` along `hobj` via `TauCeti.AInfinityFunctor.toTargetHom`, both
functors are represented by path-compatible `A∞` morphisms from `ℬ.toAInfinityAlgebra` into the
common induced total algebra `(𝒞.induced ℱ.obj).toAInfinityAlgebra`, without any injectivity
hypothesis on `ℱ.obj`.

This module establishes the recursive structure and word-level path compatibility of twisted
`(F, G)`-coderivations on reduced tensor coalgebras, and constructs the path-compatible reduced
natural transformation subcomplex between parallel `A∞` functors:

1. **Recursive `(F, G)`-coderivations and word-level path compatibility**:
   `TauCeti.ReducedTensorWords.gradedCoderivAlong` reconstructs any `q`-twisted
   `(coalgHom R f, coalgHom R g)`-coderivation recursively from its suspended Taylor map `t`, and
   `TauCeti.GradedLinearQuiver.coderivationAlong_mem_composableWords` and
   `TauCeti.GradedLinearQuiver.coderivationAlong_mem_nonComposableWords` prove that path-compatible
   Taylor components force the full coderivation to preserve composable and non-composable words.
2. **Reduced natural transformation subcomplex**:
   `TauCeti.AInfinityFunctor.reducedTransformationCochains` carves out the `R`-submodule of
   path-compatible reduced transformations inside `AInfinityHom.reducedTransformationCochains`,
   closed under the graded bar-commutator differential
   `TauCeti.AInfinityFunctor.reducedTransformationDifferential`, assembling into
   `TauCeti.AInfinityFunctor.reducedTransformationComplex` with monomorphic cochain inclusion
   `TauCeti.AInfinityFunctor.reducedTransformationComplexInclusion` and closed degree-zero cocycle
   `TauCeti.AInfinityFunctor.barMapSubBarMapCochain`.

## Main declarations

* `TauCeti.ReducedTensorWords.gradedCoderivAlong`: recursive `q`-twisted coderivation along two
  coalgebra morphisms with prescribed suspended Taylor map.
* `TauCeti.ReducedTensorWords.isGradedCoderivationAlong_gradedCoderivAlong`,
  `TauCeti.ReducedTensorWords.IsGradedCoderivationAlong.eq_gradedCoderivAlong`: twisted
  coderivation law and uniqueness from letter components.
* `TauCeti.GradedLinearQuiver.coderivationAlong_mem_composableWords`,
  `TauCeti.GradedLinearQuiver.coderivationAlong_mem_nonComposableWords`,
  `TauCeti.GradedLinearQuiver.IsWordPathCompatible.comp_coderivationAlong`,
  `TauCeti.GradedLinearQuiver.isHomogeneous_gradedCoderivAlong`,
  `TauCeti.GradedLinearQuiver.map_gradedCoderivAlong_of_mem_composableWords`: word-level path
  compatibility, homogeneity, and functoriality on composable words.
* `TauCeti.AInfinityFunctor.transportHom`, `TauCeti.AInfinityFunctor.toTargetHom`: transport of Hom
  morphisms and underlying total `A∞` morphisms along `ℱ.obj = 𝒢.obj`.
* `TauCeti.AInfinityFunctor.reducedTransformationCochains`,
  `TauCeti.AInfinityFunctor.reducedTransformationDifferential`,
  `TauCeti.AInfinityFunctor.reducedTransformationComplex`,
  `TauCeti.AInfinityFunctor.reducedTransformationComplexInclusion`,
  `TauCeti.AInfinityFunctor.barMapSubBarMapCochain`: path-compatible reduced natural transformation
  subcomplex, monomorphic inclusion, and bar-map difference cocycle.
-/

public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

/-! ### Recursive expansion and path compatibility of twisted `(F, G)`-coderivations -/

namespace ReducedTensorWords

section GradedCoderivAlong

universe uR uM uN

variable {R : Type uR} {M : Type uM} {N : Type uN} [CommRing R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Length-`n` component of the `q`-twisted `(coalgHom R f, coalgHom R g)`-coderivation generated
by a suspended Taylor map `t`. -/
private noncomputable def gradedCoderivAlongComponent (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) :
    (n : ℕ) → TensorPower R n M →ₗ[R] ReducedTensorWords R N
  | n =>
    (if h : 0 < n then ofLetter R N ∘ₗ t ∘ₗ of R M ⟨n, h⟩ else 0) +
      ∑ d : Fin n, if hd : 0 < d.val then
        (TensorProduct.lift ((prepend R N).compl₁₂ (t ∘ₗ of R M ⟨d.val, hd⟩) (coalgHom R g)) ∘ₗ
            LinearMap.lTensor _ (of R M ⟨n - d.val, by have := d.isLt; omega⟩) ∘ₗ
            TensorPower.splitAt R M n d.val d.isLt.le) +
          (TensorProduct.lift ((prepend R N).compl₁₂
              (f ∘ₗ ReducedTensorWords.map (R := R) (G.koszulTwist q) ∘ₗ of R M ⟨d.val, hd⟩)
              (gradedCoderivAlongComponent G q f g t (n - d.val))) ∘ₗ
            TensorPower.splitAt R M n d.val d.isLt.le)
        else 0
termination_by n => n
decreasing_by have := d.isLt; omega

/-- The `q`-twisted `(coalgHom R f, coalgHom R g)`-coderivation between reduced tensor coalgebras
with prescribed suspended Taylor components `t`. -/
noncomputable def gradedCoderivAlong (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) :
    ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N :=
  DirectSum.toModule R {n : ℕ // 0 < n} _ fun n ↦ gradedCoderivAlongComponent G q f g t n.val


private theorem gradedCoderivAlong_of_tprod (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    gradedCoderivAlong G q f g t (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x)) =
      ofLetter R N (t (subword R x 0 n)) +
        ∑ d ∈ Finset.range n,
          (prepend R N (t (subword R x 0 d)) (coalgHom R g (subword R x d (n - d))) +
            prepend R N
              (f (ReducedTensorWords.map (R := R) (G.koszulTwist q) (subword R x 0 d)))
              (gradedCoderivAlong G q f g t (subword R x d (n - d)))) := by
  rw [gradedCoderivAlong, toModule_of, gradedCoderivAlongComponent]
  dsimp only
  rw [dite_eq_left hn, ← of_tprod_eq_subword R hn x]
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply]
  congr 1
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases Nat.eq_zero_or_pos d.val with hd | hd
  · rw [dite_eq_right (by omega), hd, subword_length_zero]
    simp
  · have hdlt := d.isLt
    rw [dite_eq_left hd, subword_eq_of_tprod R x hd (by omega),
      subword_eq_of_tprod R x (a := d.val) (b := n - d.val) (by omega) (by omega), toModule_of]
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      TensorPower.splitAt_tprod, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply]
    have hx :
        of R M ⟨d.val, hd⟩
            (PiTensorProduct.tprod R fun i : Fin d.val ↦ x (Fin.castLE d.isLt.le i)) =
          of R M ⟨d.val, hd⟩
            (PiTensorProduct.tprod R fun j : Fin d.val ↦ x ⟨0 + j.val, by omega⟩) :=
      of_tprod_congr R M hd rfl fun j ↦ congrArg x (Fin.ext (by simp))
    rw [hx]

/-- Recursive evaluation rule of `gradedCoderivAlong` on a consecutive subblock of a word. -/
theorem gradedCoderivAlong_subword (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) {n : ℕ} (x : Fin n → M) (a b : ℕ) :
    gradedCoderivAlong G q f g t (subword R x a b) =
      ofLetter R N (t (subword R x a b)) +
        ∑ d ∈ Finset.range b,
          (prepend R N (t (subword R x a d)) (coalgHom R g (subword R x (a + d) (b - d))) +
            prepend R N
              (f (ReducedTensorWords.map (R := R) (G.koszulTwist q) (subword R x a d)))
              (gradedCoderivAlong G q f g t (subword R x (a + d) (b - d)))) := by
  by_cases h : 0 < b ∧ a + b ≤ n
  · obtain ⟨hb, hab⟩ := h
    have hy : ∀ c d : ℕ, c + d ≤ b → subword R (fun j : Fin b ↦ x ⟨a + j.val, by omega⟩) c d =
        subword R x (a + c) d := fun c d hcd ↦
      subword_congr R _ x hcd (by omega) fun j _ ↦ congrArg x (Fin.ext (by simp only; omega))
    have hx := congrArg (gradedCoderivAlong G q f g t) (subword_eq_of_tprod R x hb hab)
    rw [hx, gradedCoderivAlong_of_tprod G q f g t hb, hy 0 b (by omega), Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_range] at hd
    rw [hy 0 d (by omega), hy d (b - d) (by omega), Nat.add_zero]
  · have hzero : subword R x a b = 0 := by
      rcases not_and_or.1 h with hb | hab
      · have hb0 : b = 0 := by omega
        rw [hb0, subword_length_zero]
      · exact subword_eq_zero_of_lt_add R x (by omega)
    rw [hzero, map_zero, map_zero, map_zero, zero_add]
    refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
    rw [Finset.mem_range] at hd
    rcases not_and_or.1 h with hb | hab
    · omega
    · rw [subword_eq_zero_of_lt_add R x (a := a + d) (by omega), map_zero, map_zero, map_zero,
        map_zero, add_zero]

/-- The letter projection of `gradedCoderivAlong` recovers the prescribed Taylor map `t`. -/
@[simp, grind =]
theorem letter_comp_gradedCoderivAlong (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) :
    letter R N ∘ₗ gradedCoderivAlong G q f g t = t := by
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, of_tprod_eq_subword R n.property, gradedCoderivAlong_subword, map_add,
    map_sum, letter_ofLetter]
  simp only [map_add, letter_prepend, add_zero, Finset.sum_const_zero]

/-- On single letters, `gradedCoderivAlong` evaluates `t` and includes it as a single letter. -/
@[simp, grind =]
theorem gradedCoderivAlong_ofLetter (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) (a : M) :
    gradedCoderivAlong G q f g t (ofLetter R M a) = ofLetter R N (t (ofLetter R M a)) := by
  have h := gradedCoderivAlong_subword G q f g t (fun _ : Fin 1 ↦ a) 0 1
  rw [subword_one R M _ Nat.one_pos, Finset.sum_range_one, subword_length_zero] at h
  simpa using h

/-- `gradedCoderivAlong G q f g t` is a `q`-twisted coderivation along `coalgHom R f` and
`coalgHom R g`. -/
theorem isGradedCoderivationAlong_gradedCoderivAlong (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) :
    IsGradedCoderivationAlong G q (coalgHom R f) (coalgHom R g)
      (gradedCoderivAlong G q f g t) := by
  set D := gradedCoderivAlong G q f g t
  set τ := ReducedTensorWords.map (R := R) (G.koszulTwist q)
  have hF_sub {n : ℕ} (x : Fin n → M) (a b : ℕ) :
      coalgHom R f (τ (subword R x a b)) =
        ofLetter R N (f (τ (subword R x a b))) +
          ∑ d ∈ Finset.range b,
            prepend R N (f (τ (subword R x a d)))
              (coalgHom R f (τ (subword R x (a + d) (b - d)))) := by
    simpa only [τ, map_subword] using coalgHom_subword f (fun i ↦ G.koszulTwist q (x i)) a b
  have key : ∀ {n : ℕ} (x : Fin n → M) (b a : ℕ),
      deconcatenation R N (D (subword R x a b)) =
        TensorProduct.map D (coalgHom R g) (deconcatenation R M (subword R x a b)) +
          TensorProduct.map (coalgHom R f) D
            (LinearMap.rTensor (ReducedTensorWords R M) τ
              (deconcatenation R M (subword R x a b))) := by
    intro n x b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a
      have hτ_dec (u v : ℕ) : LinearMap.rTensor (ReducedTensorWords R M) τ
          (deconcatenation R M (subword R x u v)) =
          ∑ c ∈ Finset.range v, τ (subword R x u c) ⊗ₜ[R] subword R x (u + c) (v - c) := by
        rw [LinearMap.rTensor_def, map_deconcatenation_subword]; simp only [LinearMap.id_apply]
      have hstep : ∀ d ∈ Finset.range b,
          deconcatenation R N
              (prepend R N (t (subword R x a d)) (coalgHom R g (subword R x (a + d) (b - d))) +
                prepend R N (f (τ (subword R x a d))) (D (subword R x (a + d) (b - d)))) =
            (ofLetter R N (t (subword R x a d)) ⊗ₜ[R] coalgHom R g (subword R x (a + d) (b - d)) +
              ∑ c ∈ Finset.range (b - d),
                (prepend R N (t (subword R x a d)) (coalgHom R g (subword R x (a + d) c)) +
                  prepend R N (f (τ (subword R x a d))) (D (subword R x (a + d) c))) ⊗ₜ[R]
                  coalgHom R g (subword R x (a + d + c) (b - d - c))) +
            (ofLetter R N (f (τ (subword R x a d))) ⊗ₜ[R] D (subword R x (a + d) (b - d)) +
              ∑ c ∈ Finset.range (b - d),
                prepend R N (f (τ (subword R x a d)))
                  (coalgHom R f (τ (subword R x (a + d) c))) ⊗ₜ[R]
                  D (subword R x (a + d + c) (b - d - c))) := by
        intro d hd
        rw [Finset.mem_range] at hd
        rw [map_add, deconcatenation_prepend, deconcatenation_prepend]
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · simp [subword_length_zero]
        · rw [(isCoalgHom_coalgHom g).deconcatenation_apply, ih (b - d) (by omega), map_add,
            map_deconcatenation_subword, map_deconcatenation_subword, hτ_dec, map_sum, map_sum,
            map_sum, map_sum]
          simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
            Finset.sum_add_distrib]
          abel
      rw [gradedCoderivAlong_subword, map_add, deconcatenation_ofLetter, zero_add, map_sum,
        map_deconcatenation_subword, hτ_dec, map_sum]
      simp only [TensorProduct.map_tmul]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      congr 1
      · have hD_sub (e : ℕ) := gradedCoderivAlong_subword G q f g t x a e
        rw [Finset.sum_add_distrib]
        conv_rhs => arg 2; ext e; rw [hD_sub e, TensorProduct.add_tmul, TensorProduct.sum_tmul]
        rw [Finset.sum_add_distrib, ← Finset.sum_range_diag_flip]
        refine congrArg _ (Finset.sum_congr rfl fun e he ↦ ?_)
        rw [Finset.mem_range] at he
        rw [Finset.sum_range_succ, Nat.sub_self, subword_length_zero]
        simp only [map_zero, add_zero, TensorProduct.zero_tmul]
        exact Finset.sum_congr rfl fun d hd ↦ by
          rw [Finset.mem_range] at hd
          rw [show a + d + (e - d) = a + e by omega, show b - d - (e - d) = b - e by omega]
      · rw [Finset.sum_add_distrib]
        simp only [hF_sub x a, TensorProduct.add_tmul, TensorProduct.sum_tmul,
          Finset.sum_add_distrib]
        rw [← Finset.sum_range_diag_flip]
        refine congrArg _ (Finset.sum_congr rfl fun e he ↦ ?_)
        rw [Finset.mem_range] at he
        rw [Finset.sum_range_succ, Nat.sub_self, subword_length_zero]
        simp only [map_zero, add_zero, TensorProduct.zero_tmul]
        exact Finset.sum_congr rfl fun d hd ↦ by
          rw [Finset.mem_range] at hd
          rw [show a + d + (e - d) = a + e by omega, show b - d - (e - d) = b - e by omega]
  rw [isGradedCoderivationAlong_iff]
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, of_tprod_eq_subword R n.property]
  exact key x n.val 0

/-- Every `q`-twisted coderivation along coalgebra morphisms `F` and `G'` equals the recursive
expansion `gradedCoderivAlong` of its letter component. -/
theorem IsGradedCoderivationAlong.eq_gradedCoderivAlong {G : InternalGrading R M ℤ} {q : ℤ}
    {F G' D : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    (hF : IsCoalgHom R F) (hG' : IsCoalgHom R G')
    (hD : IsGradedCoderivationAlong G q F G' D) :
    D = gradedCoderivAlong G q (letter R N ∘ₗ F) (letter R N ∘ₗ G') (letter R N ∘ₗ D) := by
  have hD' := isGradedCoderivationAlong_gradedCoderivAlong G q
    (letter R N ∘ₗ F) (letter R N ∘ₗ G') (letter R N ∘ₗ D)
  rw [← hF.eq_coalgHom, ← hG'.eq_coalgHom] at hD'
  exact hD.eq_of_letter_comp_eq hD' (letter_comp_gradedCoderivAlong _ _ _ _ _).symm

end GradedCoderivAlong

end ReducedTensorWords

namespace GradedLinearQuiver

section CoderivAlongPathCompatible

open ReducedTensorWords

universe u u' v v' w

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  {E : Type u'} [GradedLinearQuiver.{u', v', w} R E] {φ : C → E}
  {f g t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R E}

private theorem ne_of_not_isComposableString_cut {a b : ℕ → C} {p s d : ℕ} (hds : d < s)
    (h : ¬ IsComposableString (fun j ↦ a (p + j)) (fun j ↦ b (p + j)) s)
    (h₁ : IsComposableString (fun j ↦ a (p + j)) (fun j ↦ b (p + j)) d)
    (h₂ : IsComposableString (fun j ↦ a (p + d + j)) (fun j ↦ b (p + d + j)) (s - d)) :
    b (p + d) ≠ a (p + d - 1) := fun e ↦ h ⟨fun i hi ↦ by
  rcases lt_trichotomy (i + 1) d with hlt | heq | hgt
  · exact h₁.eq i hlt
  · simpa [show p + (i + 1) = p + d by omega, show p + i = p + d - 1 by omega] using e
  · simpa [show p + (i + 1) = p + d + (i - d + 1) by omega,
        show p + i = p + d + (i - d) by omega]
      using h₂.eq (i - d) (by omega)⟩

private theorem IsWordPathCompatible.gradedCoderivAlong_subword_mem
    (hf : IsWordPathCompatible φ f) (hg : IsWordPathCompatible φ g)
    (ht : IsWordPathCompatible φ t) (c q : ℤ) {n : ℕ} {a b : ℕ → C} {z : ℕ → TotalHom R C}
    (hz : ∀ i < n, z i ∈ LinearMap.range (homInclusion (R := R) (a i) (b i)))
    (hab : IsComposableString a b n) (s : ℕ) :
    ∀ p, 0 < s → p + s ≤ n →
      gradedCoderivAlong ((totalGrading R C).shift c) q f g t
        (subword R (fun i : Fin n ↦ z i) p s) ∈
        composableWords R (φ (a (p + s - 1))) (φ (b p)) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p hs hps
    rw [gradedCoderivAlong_subword]
    refine add_mem (ofLetter_mem_composableWords (ht.mem_range_of_mem_composableWords
      (subword_mem_composableWords hz (hab.block hps)))) (Submodule.sum_mem _ fun d hd ↦ ?_)
    rw [Finset.mem_range] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · simp
    · have hjoin : b (p + d) = a (p + d - 1) := by
        simpa [show p + d - 1 + 1 = p + d by omega] using hab.eq (p + d - 1) (by omega)
      have hsub_left : subword R (fun i : Fin n ↦ z i) p d ∈
          composableWords R (a (p + d - 1)) (b p) :=
        subword_mem_composableWords hz (hab.block (by omega))
      have hsub_right : subword R (fun i : Fin n ↦ z i) (p + d) (s - d) ∈
          composableWords R (a (p + s - 1)) (a (p + d - 1)) := by
        have hr := subword_mem_composableWords hz (s := s - d) (p := p + d) (hab.block (by omega))
        rwa [show p + d + (s - d) - 1 = p + s - 1 by omega, hjoin] at hr
      have hτ_left : ReducedTensorWords.map (R := R)
          (((totalGrading R C).shift c).koszulTwist q)
          (subword R (fun i : Fin n ↦ z i) p d) ∈ composableWords R (a (p + d - 1)) (b p) :=
        map_mem_composableWords (φ := id)
          (fun X Y u ↦ koszulTwist_shift_mem_range c q (LinearMap.mem_range_self _ u)) hsub_left
      have hrest := ih (s - d) (by omega) (p + d) (by omega) (by omega)
      rw [show p + d + (s - d) - 1 = p + s - 1 by omega, hjoin] at hrest
      exact add_mem
        (prepend_mem_composableWords (ht.mem_range_of_mem_composableWords hsub_left)
          (hg.coalgHom_mem_composableWords hsub_right))
        (prepend_mem_composableWords (hf.mem_range_of_mem_composableWords hτ_left) hrest)

/-- For path-compatible Taylor maps `f`, `g`, `t` along `φ`, the recursive twisted coderivation
`gradedCoderivAlong` maps composable words from `X` to `Y` into composable words from `φ X` to
`φ Y`. -/
theorem IsWordPathCompatible.gradedCoderivAlong_mem_composableWords
    (hf : IsWordPathCompatible φ f) (hg : IsWordPathCompatible φ g)
    (ht : IsWordPathCompatible φ t) (c q : ℤ) {X Y : C}
    {w : ReducedTensorWords R (TotalHom R C)} (hw : w ∈ composableWords R X Y) :
    gradedCoderivAlong ((totalGrading R C).shift c) q f g t w ∈ composableWords R (φ X) (φ Y) := by
  refine composableWords_induction (fun n hn a b z hz hab ha hb ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r x hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hw
  subst ha hb
  rw [of_tprod_eq_subword R hn]
  simpa using hf.gradedCoderivAlong_subword_mem hg ht c q hz hab n 0 hn (by omega)

private theorem IsWordPathCompatible.gradedCoderivAlong_subword_mem_nonComposableWords
    (hf : IsWordPathCompatible φ f) (hg : IsWordPathCompatible φ g)
    (ht : IsWordPathCompatible φ t) (hφ : Function.Injective φ) (c q : ℤ) {n : ℕ}
    {a b : ℕ → C} {z : ℕ → TotalHom R C}
    (hz : ∀ i < n, z i ∈ LinearMap.range (homInclusion (R := R) (a i) (b i))) (s : ℕ) :
    ∀ p, p + s ≤ n → ¬ IsComposableString (fun j ↦ a (p + j)) (fun j ↦ b (p + j)) s →
      gradedCoderivAlong ((totalGrading R C).shift c) q f g t
        (subword R (fun i : Fin n ↦ z i) p s) ∈ nonComposableWords R E := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p hps hns
    rw [gradedCoderivAlong_subword,
      ht.eq_zero_of_mem_nonComposableWords (subword_mem_nonComposableWords hz hns),
      map_zero, zero_add]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    rw [Finset.mem_range] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · simp
    by_cases h₁ : IsComposableString (fun j ↦ a (p + j)) (fun j ↦ b (p + j)) d
    · have hw₁ : subword R (fun i : Fin n ↦ z i) p d ∈
          composableWords R (a (p + d - 1)) (b p) :=
        subword_mem_composableWords hz h₁
      have hτ₁ : ReducedTensorWords.map (R := R)
          (((totalGrading R C).shift c).koszulTwist q)
          (subword R (fun i : Fin n ↦ z i) p d) ∈ composableWords R (a (p + d - 1)) (b p) :=
        map_mem_composableWords (φ := id)
          (fun X Y u ↦ koszulTwist_shift_mem_range c q (LinearMap.mem_range_self _ u)) hw₁
      have hu_t := ht.mem_range_of_mem_composableWords hw₁
      have hu_f := hf.mem_range_of_mem_composableWords hτ₁
      by_cases h₂ : IsComposableString (fun j ↦ a (p + d + j)) (fun j ↦ b (p + d + j)) (s - d)
      · have hw₂ : subword R (fun i : Fin n ↦ z i) (p + d) (s - d) ∈
            composableWords R (a (p + d + (s - d) - 1)) (b (p + d)) :=
          subword_mem_composableWords hz h₂
        have hne : φ (b (p + d)) ≠ φ (a (p + d - 1)) := fun e ↦
          ne_of_not_isComposableString_cut hd hns h₁ h₂ (hφ e)
        exact add_mem
          (prepend_mem_nonComposableWords_of_ne hu_t (hg.coalgHom_mem_composableWords hw₂) hne)
          (prepend_mem_nonComposableWords_of_ne hu_f
            (hf.gradedCoderivAlong_mem_composableWords hg ht c q hw₂) hne)
      · have hw₂_nc : subword R (fun i : Fin n ↦ z i) (p + d) (s - d) ∈ nonComposableWords R C :=
          subword_mem_nonComposableWords hz h₂
        exact add_mem
          (prepend_mem_nonComposableWords (hg.coalgHom_mem_nonComposableWords hφ hw₂_nc))
          (prepend_mem_nonComposableWords (ih (s - d) (by omega) (p + d) (by omega) h₂))
    · have hw₁_nc : subword R (fun i : Fin n ↦ z i) p d ∈ nonComposableWords R C :=
        subword_mem_nonComposableWords hz h₁
      have hτ₁_nc : ReducedTensorWords.map (R := R)
          (((totalGrading R C).shift c).koszulTwist q)
          (subword R (fun i : Fin n ↦ z i) p d) ∈ nonComposableWords R C :=
        map_mem_nonComposableWords (φ := id)
          (fun X Y u ↦ koszulTwist_shift_mem_range c q (LinearMap.mem_range_self _ u))
          Function.injective_id hw₁_nc
      rw [ht.eq_zero_of_mem_nonComposableWords hw₁_nc,
        hf.eq_zero_of_mem_nonComposableWords hτ₁_nc]
      simp

/-- Along an injective object map `φ`, `gradedCoderivAlong` of path-compatible Taylor maps preserves
non-composable words. -/
theorem IsWordPathCompatible.gradedCoderivAlong_mem_nonComposableWords
    (hf : IsWordPathCompatible φ f) (hg : IsWordPathCompatible φ g)
    (ht : IsWordPathCompatible φ t) (hφ : Function.Injective φ) (c q : ℤ)
    {w : ReducedTensorWords R (TotalHom R C)} (hw : w ∈ nonComposableWords R C) :
    gradedCoderivAlong ((totalGrading R C).shift c) q f g t w ∈ nonComposableWords R E := by
  refine nonComposableWords_induction (fun n hn a b z hz hab ↦ ?_) (by simp)
    (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r x hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hw
  rw [of_tprod_eq_subword R hn]
  exact hf.gradedCoderivAlong_subword_mem_nonComposableWords hg ht hφ c q hz n 0 (by omega)
    (by simpa using hab)

/-- **Path compatibility of twisted `(F, G)`-coderivations**: if `F` and `G` are coalgebra morphisms
with path-compatible Taylor components along `φ` and `D` is a `q`-twisted `(F, G)`-coderivation
whose letter component `letter ∘ D` is path-compatible along `φ`, then `D` maps composable words
from `X` to `Y` into composable words from `φ X` to `φ Y`. -/
theorem coderivationAlong_mem_composableWords {c q : ℤ}
    {F G D : ReducedTensorWords R (TotalHom R C) →ₗ[R] ReducedTensorWords R (TotalHom R E)}
    (hF : IsCoalgHom R F) (hG : IsCoalgHom R G)
    (hf : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ F))
    (hg : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ G))
    (hD : IsGradedCoderivationAlong ((totalGrading R C).shift c) q F G D)
    (ht : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ D))
    {X Y : C} {w : ReducedTensorWords R (TotalHom R C)} (hw : w ∈ composableWords R X Y) :
    D w ∈ composableWords R (φ X) (φ Y) := by
  rw [hD.eq_gradedCoderivAlong hF hG]
  exact hf.gradedCoderivAlong_mem_composableWords hg ht c q hw

/-- **Non-composable word preservation for twisted `(F, G)`-coderivations**: along an injective map
of objects `φ`, any `q`-twisted `(F, G)`-coderivation `D` with path-compatible Taylor components
sends non-composable words to non-composable words. -/
theorem coderivationAlong_mem_nonComposableWords {c q : ℤ}
    {F G D : ReducedTensorWords R (TotalHom R C) →ₗ[R] ReducedTensorWords R (TotalHom R E)}
    (hF : IsCoalgHom R F) (hG : IsCoalgHom R G)
    (hf : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ F))
    (hg : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ G))
    (hφ : Function.Injective φ)
    (hD : IsGradedCoderivationAlong ((totalGrading R C).shift c) q F G D)
    (ht : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ D))
    {w : ReducedTensorWords R (TotalHom R C)} (hw : w ∈ nonComposableWords R C) :
    D w ∈ nonComposableWords R E := by
  rw [hD.eq_gradedCoderivAlong hF hG]
  exact hf.gradedCoderivAlong_mem_nonComposableWords hg ht hφ c q hw

/-- Composing a path-compatible map along `ψ` with a path-compatible twisted `(F, G)`-coderivation
along an injective object map `φ` yields a path-compatible map along `ψ ∘ φ`. -/
theorem IsWordPathCompatible.comp_coderivationAlong {D₀ : Type*} [GradedLinearQuiver R D₀]
    {ψ : E → D₀} {s : ReducedTensorWords R (TotalHom R E) →ₗ[R] TotalHom R D₀}
    (hs : IsWordPathCompatible ψ s) {c q : ℤ}
    {F G D : ReducedTensorWords R (TotalHom R C) →ₗ[R] ReducedTensorWords R (TotalHom R E)}
    (hF : IsCoalgHom R F) (hG : IsCoalgHom R G)
    (hf : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ F))
    (hg : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ G))
    (hφ : Function.Injective φ)
    (hD : IsGradedCoderivationAlong ((totalGrading R C).shift c) q F G D)
    (ht : IsWordPathCompatible φ (letter R (TotalHom R E) ∘ₗ D)) :
    IsWordPathCompatible (ψ ∘ φ) (s ∘ₗ D) where
  mem_range_of_mem_composableWords hw :=
    hs.mem_range_of_mem_composableWords
      (coderivationAlong_mem_composableWords hF hG hf hg hD ht hw)
  eq_zero_of_mem_nonComposableWords hw :=
    hs.eq_zero_of_mem_nonComposableWords
      (coderivationAlong_mem_nonComposableWords hF hG hf hg hφ hD ht hw)


/-- **Homogeneity of `gradedCoderivAlong`**: if `f` and `g` have degree `0` and `t` has degree `r`
for the total letter gradings, then `gradedCoderivAlong G q f g t` is homogeneous of degree `r`. -/
theorem isHomogeneous_gradedCoderivAlong {M N : Type*} [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N]
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ} {q r : ℤ}
    {f g t : ReducedTensorWords R M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f (gradedPiece G) H.piece 0)
    (hg : LinearMap.IsHomogeneous g (gradedPiece G) H.piece 0)
    (ht : LinearMap.IsHomogeneous t (gradedPiece G) H.piece r) :
    LinearMap.IsHomogeneous (gradedCoderivAlong G q f g t) (gradedPiece G) (gradedPiece H) r := by
  have hcoalg_g := isHomogeneous_coalgHom hg
  have hτ : LinearMap.IsHomogeneous (ReducedTensorWords.map (R := R) (G.koszulTwist q))
      (gradedPiece G) (gradedPiece G) 0 :=
    isHomogeneous_map G G (LinearMap.isHomogeneous_def.2 fun p m hm ↦ by
      rw [add_zero, G.koszulTwist_apply_of_mem hm q]
      exact Submodule.smul_mem _ _ hm)
  rw [LinearMap.isHomogeneous_def]
  intro D z hz
  refine gradedPiece_induction
    (motive := fun w ↦ gradedCoderivAlong G q f g t w ∈ gradedPiece H (D + r)) hz ?_ ?_ ?_
  · intro n hn 𝒟 x hx hD
    set deg : ℕ → ℤ := fun k ↦ if h : k < n then 𝒟 ⟨k, h⟩ else 0 with hdeg
    have hxdeg : ∀ i : Fin n, x i ∈ G.piece (deg i) := fun i ↦ by simpa [hdeg] using hx i
    have key : ∀ b a : ℕ, 0 < b → a + b ≤ n →
        gradedCoderivAlong G q f g t (subword R x a b) ∈
          gradedPiece H ((∑ j ∈ Finset.range b, deg (a + j)) + r) := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ih =>
        intro a hb hab
        rw [gradedCoderivAlong_subword]
        refine add_mem ?_ (Submodule.sum_mem _ fun d hd ↦ ?_)
        · exact ofLetter_mem_gradedPiece H
            (ht.map_mem (subword_mem_gradedPiece x deg hxdeg a b))
        · rw [Finset.mem_range] at hd
          rcases Nat.eq_zero_or_pos d with rfl | hd0
          · simp
          · have hsum : (∑ j ∈ Finset.range b, deg (a + j)) + r =
                ((∑ j ∈ Finset.range d, deg (a + j)) + r) +
                  ∑ j ∈ Finset.range (b - d), deg (a + d + j) := by
              rw [← Nat.add_sub_cancel' hd.le, Finset.sum_range_add, Nat.add_sub_cancel_left]
              simp only [Nat.add_assoc]
              ring
            have hsum' : (∑ j ∈ Finset.range b, deg (a + j)) + r =
                (∑ j ∈ Finset.range d, deg (a + j)) +
                  ((∑ j ∈ Finset.range (b - d), deg (a + d + j)) + r) := by
              rw [← Nat.add_sub_cancel' hd.le, Finset.sum_range_add, Nat.add_sub_cancel_left]
              simp only [Nat.add_assoc]
              ring
            refine add_mem ?_ ?_
            · rw [hsum]
              exact prepend_mem_gradedPiece
                (ht.map_mem (subword_mem_gradedPiece x deg hxdeg a d))
                (by simpa only [add_zero] using
                  hcoalg_g.map_mem (subword_mem_gradedPiece x deg hxdeg (a + d) (b - d)))
            · rw [hsum']
              have hτ_mem : ReducedTensorWords.map (R := R) (G.koszulTwist q) (subword R x a d) ∈
                  gradedPiece G (∑ j ∈ Finset.range d, deg (a + j)) := by
                simpa only [add_zero] using hτ.map_mem (subword_mem_gradedPiece x deg hxdeg a d)
              exact prepend_mem_gradedPiece
                (by simpa only [add_zero] using hf.map_mem hτ_mem)
                (ih (b - d) (by omega) (a + d) (by omega) (by omega))
    have hsum : ∑ j ∈ Finset.range n, deg (0 + j) = D := by
      rw [← hD, ← Fin.sum_univ_eq_sum_range (fun j ↦ deg (0 + j)) n]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hdeg]
    rw [of_tprod_eq_subword R hn, ← hsum]
    exact key n 0 hn (by omega)
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

/-- **Relations on composable words extend to recursive twisted coderivations.** -/
theorem map_gradedCoderivAlong_of_mem_composableWords {M₁ N N₁ : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid N] [Module R N]
    [AddCommMonoid N₁] [Module R N₁]
    {G : InternalGrading R (TotalHom R C) ℤ} {G₁ : InternalGrading R M₁ ℤ}
    {Θ : TotalHom R C →ₗ[R] M₁} (hΘ : LinearMap.IsHomogeneous Θ G.piece G₁.piece 0)
    {Θ' : N →ₗ[R] N₁}
    {f g t : ReducedTensorWords R (TotalHom R C) →ₗ[R] N}
    {f₁ g₁ t₁ : ReducedTensorWords R M₁ →ₗ[R] N₁} (q : ℤ)
    (hf : ∀ X Y : C, ∀ w ∈ composableWords R X Y,
      Θ' (f w) = f₁ (ReducedTensorWords.map (R := R) Θ w))
    (hg : ∀ X Y : C, ∀ w ∈ composableWords R X Y,
      Θ' (g w) = g₁ (ReducedTensorWords.map (R := R) Θ w))
    (ht : ∀ X Y : C, ∀ w ∈ composableWords R X Y,
      Θ' (t w) = t₁ (ReducedTensorWords.map (R := R) Θ w))
    (hτ_mem : ∀ X Y : C, ∀ w ∈ composableWords R X Y,
      ReducedTensorWords.map (R := R) (G.koszulTwist q) w ∈ composableWords R X Y)
    {X Y : C} {w : ReducedTensorWords R (TotalHom R C)}
    (hw : w ∈ composableWords R X Y) :
    ReducedTensorWords.map (R := R) Θ' (gradedCoderivAlong G q f g t w) =
      gradedCoderivAlong G₁ q f₁ g₁ t₁ (ReducedTensorWords.map (R := R) Θ w) := by
  refine composableWords_induction (fun n hn a b z hz hab _ _ ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    (fun r x hx ↦ by simp only [map_smul, hx]) hw
  rw [of_tprod_eq_subword R hn, map_subword]
  have hτΘ : ∀ u, ReducedTensorWords.map (R := R) (G₁.koszulTwist q)
      (ReducedTensorWords.map (R := R) Θ u) =
      ReducedTensorWords.map (R := R) Θ (ReducedTensorWords.map (R := R) (G.koszulTwist q) u) := by
    intro u
    have hcomm : G₁.koszulTwist q ∘ₗ Θ = Θ ∘ₗ G.koszulTwist q := by
      ext m
      simpa using hΘ.koszulTwist_apply q m
    rw [← LinearMap.comp_apply, ← map_comp, hcomm, map_comp, LinearMap.comp_apply]
  suffices key : ∀ s p,
      ReducedTensorWords.map (R := R) Θ'
        (gradedCoderivAlong G q f g t (subword R (fun i : Fin n ↦ z i) p s)) =
      gradedCoderivAlong G₁ q f₁ g₁ t₁ (subword R (fun i : Fin n ↦ Θ (z i)) p s) from key n 0
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p
    have ht_block (d : ℕ) : Θ' (t (subword R (fun i : Fin n ↦ z i) p d)) =
        t₁ (subword R (fun i : Fin n ↦ Θ (z i)) p d) := by
      obtain ⟨U, V, hUV⟩ := exists_subword_mem_composableWords hz hab p d
      rw [ht U V _ hUV, map_subword]
    have hf_block (d : ℕ) :
        Θ' (f (ReducedTensorWords.map (R := R) (G.koszulTwist q)
          (subword R (fun i : Fin n ↦ z i) p d))) =
        f₁ (ReducedTensorWords.map (R := R) (G₁.koszulTwist q)
          (subword R (fun i : Fin n ↦ Θ (z i)) p d)) := by
      obtain ⟨U, V, hUV⟩ := exists_subword_mem_composableWords hz hab p d
      rw [hf U V _ (hτ_mem U V _ hUV), ← map_subword R Θ, hτΘ]
    rw [gradedCoderivAlong_subword, gradedCoderivAlong_subword, map_add, map_ofLetter,
      ht_block, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun d hd ↦ ?_)
    rw [Finset.mem_range] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · simp
    · obtain ⟨U, V, hUV⟩ := exists_subword_mem_composableWords hz hab (p + d) (s - d)
      have hg_rest : ReducedTensorWords.map (R := R) Θ'
          (coalgHom R g (subword R (fun i : Fin n ↦ z i) (p + d) (s - d))) =
          coalgHom R g₁ (subword R (fun i : Fin n ↦ Θ (z i)) (p + d) (s - d)) := by
        rw [map_coalgHom_of_mem_composableWords hg hUV, map_subword]
      rw [map_add, map_prepend, map_prepend, ht_block, hf_block, hg_rest,
        ih (s - d) (by omega) (p + d)]

end CoderivAlongPathCompatible

end GradedLinearQuiver

/-! ### Reduced natural transformations and homotopies of `A∞` functors -/

namespace AInfinityFunctor

section TransportHom

open GradedLinearQuiver

universe u₁ u₂ v₂ w

variable {R : Type w} [CommRing R] {C : Type u₁}
  {D : Type u₂} [GradedLinearQuiver.{u₂, v₂, w} R D]

/-- Transport a morphism between Hom modules along an equality of object maps. -/
@[expose]
noncomputable def transportHom {F G : C → D} (hFG : F = G) (X Y : C) :
    homModule (R := R) (G X) (G Y) ≃ₗ[R] homModule (R := R) (F X) (F Y) :=
  hFG ▸ LinearEquiv.refl R (homModule (R := R) (F X) (F Y))

/-- Transporting a morphism along `rfl` is the identity. -/
@[simp, grind =]
theorem transportHom_rfl {F : C → D} (X Y : C) (g : homModule (R := R) (F X) (F Y)) :
    transportHom (rfl : F = F) X Y g = g :=
  (rfl)

end TransportHom

section ParallelFunctors

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver ReducedTensorWords

universe u₁ u₂ v₁ v₂ w

variable {R : Type w} [CommRing R]
  {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
  {D : Type u₂} [GradedLinearQuiver.{u₂, v₂, w} R D]
  {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}

/-- Transport the underlying `A∞` morphism of total algebras of `𝒢` along an equality of object
maps `hobj : ℱ.obj = 𝒢.obj` so that both land in `(𝒞.induced ℱ.obj).toAInfinityAlgebra`. -/
@[expose]
noncomputable def toTargetHom {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) :
    AInfinityHom ℬ.toAInfinityAlgebra (𝒞.induced ℱ.obj).toAInfinityAlgebra :=
  hobj ▸ 𝒢.toAInfinityHom

/-- Defining equality of `TauCeti.AInfinityFunctor.toTargetHom`. -/
theorem toTargetHom_def {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) :
    ℱ.toTargetHom hobj = hobj ▸ 𝒢.toAInfinityHom :=
  (rfl)

/-- Transporting `ℱ.toAInfinityHom` along `rfl` recovers `ℱ.toAInfinityHom`. -/
@[simp, grind =]
theorem toTargetHom_rfl (ℱ : AInfinityFunctor ℬ 𝒞) :
    ℱ.toTargetHom (rfl : ℱ.obj = ℱ.obj) = ℱ.toAInfinityHom :=
  (rfl)

/-- The Taylor map of `ℱ.toTargetHom hobj` is word-path-compatible along `InducedQuiver.mk`. -/
theorem isWordPathCompatible_taylor_toTargetHom {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) :
    IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj)) (ℱ.toTargetHom hobj).taylor := by
  rcases 𝒢 with ⟨G, g, hG⟩
  dsimp only at hobj
  subst G
  exact (AInfinityFunctor.mk ℱ.obj g hG).isWordPathCompatible_taylor

/-- On Hom modules, the linear part of `ℱ.toTargetHom hobj` agrees with `𝒢.map X Y` transported
along `hobj`. -/
theorem homInclusion_transportHom_map {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj)
    (X Y : C) (f : homModule (R := R) X Y) :
    homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩
        (transportHom hobj X Y (𝒢.map X Y f)) =
      (ℱ.toTargetHom hobj).linearPart (homInclusion X Y f) := by
  rcases 𝒢 with ⟨G, g, hG⟩
  dsimp only at hobj
  subst G
  exact (AInfinityFunctor.mk ℱ.obj g hG).homInclusion_map X Y f

/-- The `R`-submodule of **reduced natural transformations of degree `p`** from `ℱ` to `𝒢` along
`hobj : ℱ.obj = 𝒢.obj`: reduced transformation cochains of suspended degree `p` between the
underlying `A∞` morphisms whose suspended Taylor components are word-path-compatible along
`InducedQuiver.mk`. -/
noncomputable def reducedTransformationCochains {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) :
    Submodule R (AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom
      (ℱ.toTargetHom hobj) p) where
  carrier := {T | IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
    (AInfinityHom.reducedTransformationCochains.taylor T)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, AInfinityHom.reducedTransformationCochains.taylor_zero,
      ← mem_wordPathCochains]
    exact zero_mem _
  add_mem' {T₁ T₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, AInfinityHom.reducedTransformationCochains.taylor_add,
      ← mem_wordPathCochains]
    exact add_mem (mem_wordPathCochains.mpr h₁) (mem_wordPathCochains.mpr h₂)
  smul_mem' r T hT := by
    rw [Set.mem_ofPred_eq, AInfinityHom.reducedTransformationCochains.taylor_smul,
      ← mem_wordPathCochains]
    exact Submodule.smul_mem _ r (mem_wordPathCochains.mpr hT)

/-- Membership in `ℱ.reducedTransformationCochains hobj p` is equivalent to word-path-compatibility
of the suspended Taylor map. -/
@[simp, grind =]
theorem mem_reducedTransformationCochains_iff {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    {hobj : ℱ.obj = 𝒢.obj} {p : ℤ}
    {T : AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom (ℱ.toTargetHom hobj) p} :
    T ∈ ℱ.reducedTransformationCochains hobj p ↔
      IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
        (AInfinityHom.reducedTransformationCochains.taylor T) :=
  Iff.rfl

namespace reducedTransformationCochains

variable {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj} {p : ℤ}

/-- The suspended Taylor map of a reduced natural transformation. -/
noncomputable def taylor (T : ℱ.reducedTransformationCochains hobj p) :
    ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D ℱ.obj) :=
  AInfinityHom.reducedTransformationCochains.taylor T.val

/-- Defining equality of `reducedTransformationCochains.taylor`. -/
theorem taylor_def (T : ℱ.reducedTransformationCochains hobj p) :
    taylor T = AInfinityHom.reducedTransformationCochains.taylor T.val :=
  (rfl)

/-- The Taylor map of the zero reduced natural transformation vanishes. -/
@[simp, grind =]
theorem taylor_zero :
    taylor (0 : ℱ.reducedTransformationCochains hobj p) = 0 :=
  AInfinityHom.reducedTransformationCochains.taylor_zero

/-- The Taylor map of a sum of reduced natural transformations is the sum of their Taylor maps. -/
@[simp, grind =]
theorem taylor_add (T₁ T₂ : ℱ.reducedTransformationCochains hobj p) :
    taylor (T₁ + T₂) = taylor T₁ + taylor T₂ :=
  AInfinityHom.reducedTransformationCochains.taylor_add T₁.val T₂.val

/-- The Taylor map of a scalar multiple of a reduced natural transformation is the corresponding
scalar multiple of its Taylor map. -/
@[simp, grind =]
theorem taylor_smul (r : R) (T : ℱ.reducedTransformationCochains hobj p) :
    taylor (r • T) = r • taylor T :=
  AInfinityHom.reducedTransformationCochains.taylor_smul r T.val

/-- The suspended Taylor map of a reduced natural transformation is word-path-compatible. -/
theorem isWordPathCompatible_taylor (T : ℱ.reducedTransformationCochains hobj p) :
    IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj)) (taylor T) :=
  T.property

/-- The suspended Taylor map of a degree-`p` reduced natural transformation has suspended degree
`p`. -/
theorem isHomogeneous_taylor (T : ℱ.reducedTransformationCochains hobj p) :
    LinearMap.IsHomogeneous (taylor T) (gradedPiece (ℬ.grading.shift 1))
      ((𝒞.induced ℱ.obj).grading.shift 1).piece p :=
  AInfinityHom.reducedTransformationCochains.isHomogeneous_taylor T.val

/-- Reduced natural transformations of a fixed degree are determined by their Taylor components. -/
@[ext]
theorem ext {T₁ T₂ : ℱ.reducedTransformationCochains hobj p}
    (h : taylor T₁ = taylor T₂) : T₁ = T₂ :=
  Subtype.ext (AInfinityHom.reducedTransformationCochains.ext h)

end reducedTransformationCochains

/-- The graded bar-commutator differential preserves word-path-compatibility of reduced
transformation cochains. -/
theorem differential_mem_reducedTransformationCochains {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ)
    (T : AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom (ℱ.toTargetHom hobj) p)
    (hT : T ∈ ℱ.reducedTransformationCochains hobj p) :
    AInfinityHom.reducedTransformationDifferential ℱ.toAInfinityHom (ℱ.toTargetHom hobj) p T ∈
      ℱ.reducedTransformationCochains hobj (p + 1) := by
  rw [mem_reducedTransformationCochains_iff,
    AInfinityHom.reducedTransformationCochains.taylor_reducedTransformationDifferential]
  have hT_cod : IsGradedCoderivationAlong ((totalGrading R C).shift 1) p
      ℱ.toAInfinityHom.barMap (ℱ.toTargetHom hobj).barMap (T : _ →ₗ[R] _) := by
    rw [← ℬ.grading_eq]
    exact AInfinityHom.reducedTransformationCochains.isGradedCoderivationAlong T
  have hℱ_t : IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
      (letter R _ ∘ₗ ℱ.toAInfinityHom.barMap) := by
    rw [← AInfinityHom.taylor_def]
    exact ℱ.isWordPathCompatible_taylor
  have h𝒢_t : IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
      (letter R _ ∘ₗ (ℱ.toTargetHom hobj).barMap) := by
    rw [← AInfinityHom.taylor_def]
    exact ℱ.isWordPathCompatible_taylor_toTargetHom hobj
  have h₁ : IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
      ((𝒞.induced ℱ.obj).taylor ∘ₗ (T : _ →ₗ[R] _)) :=
    (𝒞.induced ℱ.obj).isWordPathCompatible_taylor.comp_coderivationAlong
      ℱ.toAInfinityHom.isCoalgHom_barMap (ℱ.toTargetHom hobj).isCoalgHom_barMap
      hℱ_t h𝒢_t (fun _ _ h ↦ congrArg InducedQuiver.obj h) hT_cod
      (by rwa [← AInfinityHom.reducedTransformationCochains.taylor_def])
  have h₂ : IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
      (AInfinityHom.reducedTransformationCochains.taylor T ∘ₗ ℬ.barDifferential) := by
    rw [AInfinityAlgebra.barDifferential_def, ℬ.grading_eq]
    exact hT.comp_gradedCoderiv ℬ.isWordPathCompatible_taylor 1 1
  rw [← mem_wordPathCochains, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  exact sub_mem (mem_wordPathCochains.mpr h₁) (Submodule.smul_mem _ _ (mem_wordPathCochains.mpr h₂))

/-- The differential on path-compatible reduced natural transformations: restriction of the graded
bar-commutator `δ(D) = b_{F₀*𝒞} ∘ D - (-1)^p D ∘ b_ℬ`. -/
noncomputable def reducedTransformationDifferential {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) :
    ℱ.reducedTransformationCochains hobj p →ₗ[R]
      ℱ.reducedTransformationCochains hobj (p + 1) :=
  (AInfinityHom.reducedTransformationDifferential ℱ.toAInfinityHom (ℱ.toTargetHom hobj) p).restrict
    (ℱ.differential_mem_reducedTransformationCochains hobj p)

/-- Coercing `ℱ.reducedTransformationDifferential hobj p T` to a total-algebra reduced
transformation cochain recovers the total-algebra differential applied to `T.1`. -/
@[simp, grind =]
theorem coe_reducedTransformationDifferential {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) (T : ℱ.reducedTransformationCochains hobj p) :
    (ℱ.reducedTransformationDifferential hobj p T :
        AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom (ℱ.toTargetHom hobj) (p + 1)) =
      AInfinityHom.reducedTransformationDifferential ℱ.toAInfinityHom
        (ℱ.toTargetHom hobj) p T.val :=
  (rfl)

/-- The differential on path-compatible reduced natural transformations squares to zero. -/
@[simp, grind =]
theorem reducedTransformationDifferential_reducedTransformationDifferential
    {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) (p : ℤ)
    (T : ℱ.reducedTransformationCochains hobj p) :
    ℱ.reducedTransformationDifferential hobj (p + 1)
      (ℱ.reducedTransformationDifferential hobj p T) = 0 := by
  apply Subtype.ext
  exact AInfinityHom.reducedTransformationDifferential_reducedTransformationDifferential p T.val

/-- Operator form of `δ ∘ δ = 0` on path-compatible reduced natural transformations. -/
theorem reducedTransformationDifferential_comp_reducedTransformationDifferential
    {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) :
    ℱ.reducedTransformationDifferential hobj (p + 1) ∘ₗ
      ℱ.reducedTransformationDifferential hobj p = 0 :=
  LinearMap.ext (ℱ.reducedTransformationDifferential_reducedTransformationDifferential hobj p)

/-- The cochain complex `Nat^•_red(ℱ, 𝒢; hobj)` of path-compatible reduced natural transformations
between parallel `A∞` functors. -/
@[expose]
noncomputable def reducedTransformationComplex {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (ℱ.reducedTransformationCochains hobj p))
    (fun p ↦ ModuleCat.ofHom (ℱ.reducedTransformationDifferential hobj p))
    (fun p ↦ ModuleCat.hom_ext
      (ℱ.reducedTransformationDifferential_comp_reducedTransformationDifferential hobj p))

/-- The degree-`p` term of `ℱ.reducedTransformationComplex hobj` is
`ℱ.reducedTransformationCochains hobj p`. -/
@[simp, grind =]
theorem reducedTransformationComplex_X {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) :
    (ℱ.reducedTransformationComplex hobj).X p =
      ModuleCat.of R (ℱ.reducedTransformationCochains hobj p) :=
  (rfl)

/-- The degree-`p` differential of `ℱ.reducedTransformationComplex hobj` is
`ℱ.reducedTransformationDifferential hobj p`. -/
@[simp, grind =]
theorem reducedTransformationComplex_d {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) :
    (ℱ.reducedTransformationComplex hobj).d p (p + 1) =
      ModuleCat.ofHom (ℱ.reducedTransformationDifferential hobj p) := by
  apply CochainComplex.of_d

/-- Monomorphic cochain inclusion of the path-compatible reduced natural transformation complex into
the total-algebra reduced transformation complex. -/
noncomputable def reducedTransformationComplexInclusion {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) :
    ℱ.reducedTransformationComplex hobj ⟶
      AInfinityHom.reducedTransformationComplex ℱ.toAInfinityHom (ℱ.toTargetHom hobj) where
  f p := ModuleCat.ofHom (ℱ.reducedTransformationCochains hobj p).subtype
  comm' p q hpq := by
    subst hpq
    rw [reducedTransformationComplex_d, AInfinityHom.reducedTransformationComplex_d]
    apply ModuleCat.hom_ext
    ext T
    rfl

/-- Applying the degree-`p` component of `ℱ.reducedTransformationComplexInclusion hobj` returns the
underlying total-algebra reduced transformation cochain. -/
@[simp, grind =]
theorem reducedTransformationComplexInclusion_f_apply {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) (p : ℤ) (T : ℱ.reducedTransformationCochains hobj p) :
    ((ℱ.reducedTransformationComplexInclusion hobj).f p).hom T = T.val :=
  (rfl)

/-- The inclusion of path-compatible reduced natural transformations into total-algebra reduced
transformations is a monomorphism of cochain complexes. -/
instance instMonoReducedTransformationComplexInclusion {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) :
    Mono (ℱ.reducedTransformationComplexInclusion hobj) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦
    (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)

/-- The difference of the bar maps of two parallel `A∞` functors is a degree-zero path-compatible
reduced natural transformation. -/
noncomputable def barMapSubBarMapCochain {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) :
    ℱ.reducedTransformationCochains hobj 0 :=
  ⟨⟨ℱ.toAInfinityHom.barMap - (ℱ.toTargetHom hobj).barMap,
      AInfinityHom.barMap_sub_barMap_mem_reducedTransformationCochains
        ℱ.toAInfinityHom (ℱ.toTargetHom hobj)⟩, by
    rw [mem_reducedTransformationCochains_iff,
      AInfinityHom.reducedTransformationCochains.taylor_def, LinearMap.comp_sub,
      ← AInfinityHom.taylor_def, ← AInfinityHom.taylor_def, ← mem_wordPathCochains]
    exact sub_mem (mem_wordPathCochains.mpr ℱ.isWordPathCompatible_taylor)
      (mem_wordPathCochains.mpr (ℱ.isWordPathCompatible_taylor_toTargetHom hobj))⟩

/-- The underlying linear map of `ℱ.barMapSubBarMapCochain hobj` is
`ℱ.toAInfinityHom.barMap - (ℱ.toTargetHom hobj).barMap`. -/
@[simp, grind =]
theorem coe_barMapSubBarMapCochain {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) :
    ((ℱ.barMapSubBarMapCochain hobj :
        AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom (ℱ.toTargetHom hobj) 0) :
      ReducedTensorWords R (TotalHom R C) →ₗ[R]
        ReducedTensorWords R (TotalHom R (InducedQuiver D ℱ.obj))) =
      ℱ.toAInfinityHom.barMap - (ℱ.toTargetHom hobj).barMap :=
  (rfl)

/-- The bar-map difference of two parallel `A∞` functors is a degree-zero cocycle in
`reducedTransformationCochains hobj 0`. -/
@[simp, grind =]
theorem reducedTransformationDifferential_barMapSubBarMapCochain {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ.obj = 𝒢.obj) :
    ℱ.reducedTransformationDifferential hobj 0 (ℱ.barMapSubBarMapCochain hobj) = 0 := by
  apply Subtype.ext
  exact AInfinityHom.reducedTransformationDifferential_barMap_sub_barMap
    ℱ.toAInfinityHom (ℱ.toTargetHom hobj)


end ParallelFunctors

end AInfinityFunctor

end TauCeti
