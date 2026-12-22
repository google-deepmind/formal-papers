module

public import PaperLib.Algebra.PolynomialIdentity.Defs.TIdeal
public import PaperLib.RingTheory.GradedAlgebra.Equiv

/-!
# Graded Polynomial Identities and $T_G$-Ideals

This module develops the general theory of $G$-graded polynomial identities and $T_G$-ideals for
internally `Additive G`-graded associative `R`-algebras over arbitrary commutative semirings and
commutative rings `R`, extending `PaperLib.Algebra.PolynomialIdentity.Defs`:

1. **Free $G$-graded associative algebra (`FreeMonoid.gradedWordDeg`, `FreeAlgebra.gradedGrading`,
   `FreeAlgebra.liftGradedAlgHom`)**: the word-degree monoid homomorphism
   `FreeMonoid (X × G) →* G`, the internal `Additive G`-grading on `FreeAlgebra R (X × G)` with its
   `GradedAlgebra` instance, and the universal lifting of graded valuations
   (`GradedAlgebra.IsGradedValuation`) to `GradedAlgHom`s.
2. **Graded polynomial satisfaction and $T_G$-ideals (`GradedAlgebra.SatisfiesGradedPoly`,
   `GradedAlgebra.gradedTIdeal`, `FreeAlgebra.IsGradedTIdeal`)**: closure under homogeneous
   decomposition and graded endomorphisms, invariance under `GradedAlgEquiv`, and characterization
   of grading support via vanishing of graded variables `FreeAlgebra.ι R (x, g)`.
3. **Bridges to ordinary polynomial identities and product formulas (`FreeAlgebra.embedNeutral`,
   `FreeAlgebra.sumOverFinset`)**: exact equivalence between neutral-variable graded identities and
   ordinary identities of `𝒜 0`, descent from equal graded $T_G$-ideals to equal ordinary
   $T$-ideals of the underlying algebras (unconditionally for arbitrary alphabets and supports),
   direct-product and `AlgEquiv` formulas for `Algebra.tIdeal`, and general graded substitution
   helpers for evaluating neutral polynomials alongside a fresh homogeneous variable.
4. **Trivial `Unit`-grading and `[Nontrivial]` witnesses**: `GradedAlgebra.unitGrading`, positive
   and negative witnesses on `ℤ`, `Matrix (Fin 2) (Fin 2) ℤ`, `FreeAlgebra ℤ (Fin 2 × Unit)`, and
   `FreeAlgebra ℤ (Fin 2 × Multiplicative ℤ)`.

## Main declarations

- `FreeMonoid.gradedWordDeg`, `FreeAlgebra.gradedGrading`,
  `FreeAlgebra.instGradedAlgebraGradedGrading`, `FreeAlgebra.ι_mem_gradedGrading`,
  `GradedAlgebra.IsGradedValuation`, `FreeAlgebra.liftGradedAlgHom`.
- `GradedAlgebra.SatisfiesGradedPoly`, `GradedAlgebra.gradedTIdeal`, `FreeAlgebra.IsGradedTIdeal`,
  `GradedAlgebra.isGradedTIdeal_gradedTIdeal`, `GradedAlgEquiv.satisfiesGradedPoly_iff`,
  `GradedAlgEquiv.gradedTIdeal_eq`, `GradedAlgebra.grade_eq_bot_iff_ι_mem_gradedTIdeal`,
  `GradedAlgebra.grade_eq_bot_iff_of_gradedTIdeal_eq`.
- `FreeAlgebra.embedNeutral`, `GradedAlgebra.satisfiesGradedPoly_embedNeutral_iff`,
  `GradedAlgebra.tIdeal_gradeZero_eq_of_gradedTIdeal_eq`, `FreeAlgebra.sumOverFinset`,
  `GradedAlgebra.satisfiesGradedPoly_sumOverFinset_iff`,
  `GradedAlgebra.tIdeal_le_of_gradedTIdeal_le`, `GradedAlgebra.tIdeal_eq_of_gradedTIdeal_eq`.
- `Algebra.tIdeal_pi_eq_iInf`, `Algebra.tIdeal_prod_eq_inf`, `Algebra.tIdeal_eq_of_algEquiv`,
  `GradedAlgebra.exists_isGradedValuation_of_injective`,
  `GradedAlgebra.exists_isGradedValuation_neutral_and_var`,
  `GradedAlgebra.satisfiesGradedPoly_lift_pair_rename_neutral_ι_iff`,
  `GradedAlgebra.satisfiesGradedPoly_rename_neutral_mul_ι_iff`,
  `GradedAlgebra.satisfiesGradedPoly_commutator_rename_neutral_ι_iff`.
- `GradedAlgebra.unitGrading`, `GradedAlgebra.instGradedAlgebraUnitGrading`,
  `GradedAlgebra.satisfiesGradedPoly_commutator_int`,
  `GradedAlgebra.isGradedTIdeal_gradedTIdeal_int`,
  `GradedAlgebra.not_satisfiesGradedPoly_commutator_matrix_fin_two`,
  `FreeAlgebra.not_isGradedTIdeal_span_ι_fin_two_unit`,
  `GradedAlgebra.isGradedValuation_ι_int`,
  `GradedAlgebra.not_isGradedValuation_const_one_multiplicative_int`.
-/

@[expose] public section

open scoped DirectSum

/-! ### 1. Free $G$-graded associative algebra `FreeAlgebra R (X × G)` -/

namespace FreeMonoid

section GradedWordDeg

variable (G : Type*) [Monoid G] {X : Type*}

/-- The monoid homomorphism `FreeMonoid (X × G) →* G` multiplying the second-coordinate `G`-degrees
of letters in a word. -/
def gradedWordDeg : FreeMonoid (X × G) →* G :=
  FreeMonoid.lift Prod.snd

/-- Definitional characterization of `FreeMonoid.gradedWordDeg` via `FreeMonoid.lift`. -/
theorem gradedWordDeg_def :
    gradedWordDeg G (X := X) = FreeMonoid.lift Prod.snd := rfl

/-- The empty word has graded degree `1`. -/
@[grind =]
theorem gradedWordDeg_one : gradedWordDeg G (1 : FreeMonoid (X × G)) = 1 :=
  map_one _

/-- A single-letter word `FreeMonoid.of p` has graded degree `p.2`. -/
@[simp, grind =]
theorem gradedWordDeg_of (p : X × G) : gradedWordDeg G (FreeMonoid.of p) = p.2 := rfl

/-- Graded word degree is multiplicative on word concatenation. -/
@[grind =]
theorem gradedWordDeg_mul (u v : FreeMonoid (X × G)) :
    gradedWordDeg G (u * v) = gradedWordDeg G u * gradedWordDeg G v :=
  map_mul _ u v

/-- Graded word degree of `FreeMonoid.ofList l` is the product of the second coordinates of `l`. -/
@[simp, grind =]
theorem gradedWordDeg_ofList (l : List (X × G)) :
    gradedWordDeg G (FreeMonoid.ofList l) = (l.map Prod.snd).prod := by
  induction l with
  | nil => simp [FreeMonoid.ofList_nil]
  | cons p ps ih => simp [FreeMonoid.ofList_cons, ih]

end GradedWordDeg

end FreeMonoid

namespace FreeAlgebra

section WordExpansion

variable {R X : Type*} [CommSemiring R]

/-- Every element of `FreeAlgebra R X` expands as a finite linear combination of generator words
weighted by `FreeAlgebra.wordCoeff`. -/
theorem eq_sum_wordCoeff_list_prod_map_ι (f : FreeAlgebra R X) :
    f = ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod := by
  apply equivMonoidAlgebraFreeMonoid.injective
  rw [map_sum, ← MonoidAlgebra.coeff_inj]
  conv_lhs => rw [← Finsupp.sum_single (equivMonoidAlgebraFreeMonoid f).coeff]
  rw [Finsupp.sum, MonoidAlgebra.coeff_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, equivMonoidAlgebraFreeMonoid_list_prod_map_ι, FreeMonoid.ofList_toList,
    MonoidAlgebra.smul_single', mul_one, MonoidAlgebra.coeff_single, wordCoeff_def]

end WordExpansion

section GradedGrading

variable (R X G : Type*) [CommSemiring R] [Monoid G]

/-- The `g`-th homogeneous `R`-submodule of `FreeAlgebra R (X × G)` for the internal
`Additive G`-grading in which each generator `(x, h)` has degree `Additive.ofMul h`. -/
def gradedGrading (g : Additive G) : Submodule R (FreeAlgebra R (X × G)) where
  carrier := {f : FreeAlgebra R (X × G) |
    ∀ w : FreeMonoid (X × G), wordCoeff f w ≠ 0 → FreeMonoid.gradedWordDeg G w = Additive.toMul g}
  zero_mem' w hw := absurd (wordCoeff_zero w) hw
  add_mem' {a b} ha hb w hw := by
    rw [wordCoeff_add] at hw
    by_cases hwa : wordCoeff a w = 0
    · exact hb w (fun hwb ↦ hw (by rw [hwa, hwb, add_zero]))
    · exact ha w hwa
  smul_mem' r {a} ha w hw := by
    rw [wordCoeff_smul, smul_eq_mul] at hw
    exact ha w (fun hwa ↦ hw (by rw [hwa, mul_zero]))

variable {R X G}

/-- Carrier characterization of `FreeAlgebra.gradedGrading`. -/
theorem gradedGrading_def (g : Additive G) :
    (gradedGrading R X G g : Set (FreeAlgebra R (X × G))) =
      {f : FreeAlgebra R (X × G) |
        ∀ w : FreeMonoid (X × G),
          wordCoeff f w ≠ 0 → FreeMonoid.gradedWordDeg G w = Additive.toMul g} := rfl

/-- Membership characterization of `FreeAlgebra.gradedGrading`. -/
@[grind =]
theorem mem_gradedGrading_iff {g : Additive G} {f : FreeAlgebra R (X × G)} :
    f ∈ gradedGrading R X G g ↔
      ∀ w : FreeMonoid (X × G),
        wordCoeff f w ≠ 0 → FreeMonoid.gradedWordDeg G w = Additive.toMul g := Iff.rfl

/-- Every generator `FreeAlgebra.ι R (x, g)` is homogeneous of degree `Additive.ofMul g`. -/
@[simp]
theorem ι_mem_gradedGrading (x : X) (g : G) :
    FreeAlgebra.ι R (x, g) ∈ gradedGrading R X G (Additive.ofMul g) := by
  classical
  intro w hw
  rw [wordCoeff_ι] at hw
  have hwl : w.toList = [(x, g)] := by
    by_contra hne
    simp [hne] at hw
  have hw_eq : w = FreeMonoid.of (x, g) := FreeMonoid.ext (by simpa using hwl)
  rw [hw_eq, FreeMonoid.gradedWordDeg_of]
  rfl

/-- Multiplicative grading instance `SetLike.GradedMonoid` on `FreeAlgebra.gradedGrading`. -/
instance instSetLikeGradedMonoidGradedGrading :
    SetLike.GradedMonoid (gradedGrading R X G) where
  one_mem w hw := by
    rw [wordCoeff_one] at hw
    have hwl : w.toList = [] := by
      by_contra hne
      simp [hne] at hw
    have hw1 : w = 1 := FreeMonoid.ext (by simpa using hwl)
    rw [hw1, map_one, toMul_zero]
  mul_mem i j a b ha hb w hw := by
    classical
    rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid a b, MonoidAlgebra.coeff_mul,
      Finsupp.sum] at hw
    obtain ⟨u, hu_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Finsupp.sum] at hsum_ne
    obtain ⟨v, hv_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have huv : u * v = w := by
      by_contra hne
      simp [hne] at hterm_ne
    have hu : wordCoeff a u ≠ 0 := by
      simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hu_mem
    have hv : wordCoeff b v ≠ 0 := by
      simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hv_mem
    rw [← huv, map_mul, ha u hu, hb v hv, toMul_add]

/-- Every generator word `(l.map (FreeAlgebra.ι R)).prod` is homogeneous of degree
`Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList l))`. -/
theorem list_prod_map_ι_mem_gradedGrading (l : List (X × G)) :
    (l.map (FreeAlgebra.ι R)).prod ∈
      gradedGrading R X G (Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList l))) := by
  induction l with
  | nil =>
    simpa [FreeMonoid.ofList_nil] using SetLike.one_mem_graded (gradedGrading R X G)
  | cons p ps ih =>
    have hdeg :
        Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList (p :: ps))) =
          Additive.ofMul p.2 +
            Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList ps)) := by
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.gradedWordDeg_of, ofMul_mul]
    rw [List.map_cons, List.prod_cons, hdeg]
    exact SetLike.GradedMul.mul_mem (ι_mem_gradedGrading p.1 p.2) ih

private theorem gradedGrading_lift_list_prod_map_ι [DecidableEq G] (l : List (X × G)) :
    FreeAlgebra.lift R (fun p : X × G ↦
        DirectSum.of (fun g ↦ gradedGrading R X G g) (Additive.ofMul p.2)
          ⟨FreeAlgebra.ι R p, ι_mem_gradedGrading p.1 p.2⟩)
        ((l.map (FreeAlgebra.ι R)).prod) =
      DirectSum.of (fun g ↦ gradedGrading R X G g)
        (Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList l)))
        ⟨(l.map (FreeAlgebra.ι R)).prod, list_prod_map_ι_mem_gradedGrading l⟩ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, FreeMonoid.ofList_nil]
    rfl
  | cons p ps ih =>
    conv_lhs => rw [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply, ih]
    rw [DirectSum.of_mul_of]
    have hdeg : Additive.ofMul p.2 +
        Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList ps)) =
      Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList (p :: ps))) := by
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.gradedWordDeg_of, ofMul_mul]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdeg rfl)

/-- Internal `Additive G`-graded algebra structure on `FreeAlgebra R (X × G)`. -/
instance instGradedAlgebraGradedGrading [DecidableEq G] :
    GradedAlgebra (gradedGrading R X G) :=
  GradedAlgebra.ofAlgHom (gradedGrading R X G)
    (FreeAlgebra.lift R fun p : X × G ↦
      DirectSum.of (fun g ↦ gradedGrading R X G g) (Additive.ofMul p.2)
        ⟨FreeAlgebra.ι R p, ι_mem_gradedGrading p.1 p.2⟩)
    (by
      ext p
      simp)
    (fun g ⟨f, hf⟩ ↦ by
      classical
      dsimp only
      conv_lhs => rw [eq_sum_wordCoeff_list_prod_map_ι f]
      rw [map_sum]
      let term : FreeMonoid (X × G) → gradedGrading R X G g := fun w ↦
        if hw : w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support then
          ⟨wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod, by
            have hw_ne : wordCoeff f w ≠ 0 := by
              simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw
            have hdeg : Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList w.toList))
                = g := by
              rw [FreeMonoid.ofList_toList, hf w hw_ne, ofMul_toMul]
            exact Submodule.smul_mem _ _ (hdeg ▸ list_prod_map_ι_mem_gradedGrading w.toList)⟩
        else 0
      have hterm : ∀ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
          FreeAlgebra.lift R (fun p : X × G ↦
              DirectSum.of (fun h ↦ gradedGrading R X G h) (Additive.ofMul p.2)
                ⟨FreeAlgebra.ι R p, ι_mem_gradedGrading p.1 p.2⟩)
              (wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod) =
            DirectSum.of (fun h ↦ gradedGrading R X G h) g (term w) := by
        intro w hw
        have hw_ne : wordCoeff f w ≠ 0 := by
          simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw
        have hdeg :
            Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList w.toList)) = g := by
          rw [FreeMonoid.ofList_toList, hf w hw_ne, ofMul_toMul]
        rw [map_smul, gradedGrading_lift_list_prod_map_ι,
          ← DirectSum.of_smul R
            (Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList w.toList)))]
        simp only [term, hw, ↓reduceDIte]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdeg rfl)
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have hsum_eq :
          (∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, (term w : FreeAlgebra R (X × G))) =
            ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
              wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod :=
        Finset.sum_congr rfl fun w hw ↦ by simp only [term, hw, ↓reduceDIte]
      exact hsum_eq.trans (eq_sum_wordCoeff_list_prod_map_ι f).symm)

end GradedGrading

end FreeAlgebra

namespace GradedAlgebra

section GradedValuation

variable {R X G A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A valuation `v : X × G → A` is a **graded valuation** on an `Additive G`-indexed family of
submodules `𝒜` if `v (x, g) ∈ 𝒜 (Additive.ofMul g)` for all `x : X` and `g : G`. -/
def IsGradedValuation (𝒜 : Additive G → Submodule R A) (v : X × G → A) : Prop :=
  ∀ (x : X) (g : G), v (x, g) ∈ 𝒜 (Additive.ofMul g)

/-- Definitional equality expanding `GradedAlgebra.IsGradedValuation`. -/
theorem isGradedValuation_def (𝒜 : Additive G → Submodule R A) (v : X × G → A) :
    IsGradedValuation 𝒜 v = ∀ (x : X) (g : G), v (x, g) ∈ 𝒜 (Additive.ofMul g) := rfl

/-- Characterization of `GradedAlgebra.IsGradedValuation`. -/
@[grind =]
theorem isGradedValuation_iff {𝒜 : Additive G → Submodule R A} {v : X × G → A} :
    IsGradedValuation 𝒜 v ↔ ∀ (x : X) (g : G), v (x, g) ∈ 𝒜 (Additive.ofMul g) := Iff.rfl

/-- The canonical generator map `FreeAlgebra.ι R : X × G → FreeAlgebra R (X × G)` is a graded
valuation for `FreeAlgebra.gradedGrading R X G`. -/
@[simp]
theorem isGradedValuation_ι [Monoid G] :
    IsGradedValuation (FreeAlgebra.gradedGrading R X G) (FreeAlgebra.ι R) :=
  fun x g ↦ FreeAlgebra.ι_mem_gradedGrading x g

/-- Any graded valuation sends a generator word `(l.map (FreeAlgebra.ι R)).prod` into the
homogeneous component of degree
`Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList l))`. -/
theorem lift_list_prod_map_ι_mem [Monoid G] {𝒜 : Additive G → Submodule R A}
    [SetLike.GradedMonoid 𝒜] {v : X × G → A} (hv : IsGradedValuation 𝒜 v) (l : List (X × G)) :
    FreeAlgebra.lift R v ((l.map (FreeAlgebra.ι R)).prod) ∈
      𝒜 (Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList l))) := by
  induction l with
  | nil =>
    simpa [FreeMonoid.ofList_nil] using SetLike.one_mem_graded 𝒜
  | cons p ps ih =>
    have hdeg :
        Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList (p :: ps))) =
          Additive.ofMul p.2 +
            Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList ps)) := by
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.gradedWordDeg_of, ofMul_mul]
    rw [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply, hdeg]
    exact SetLike.GradedMul.mul_mem (hv p.1 p.2) ih

/-- Lifting a graded valuation sends every homogeneous element of
`FreeAlgebra.gradedGrading R X G g` into `𝒜 g`. -/
theorem lift_mem_of_mem_gradedGrading [Monoid G] {𝒜 : Additive G → Submodule R A}
    [SetLike.GradedMonoid 𝒜] {v : X × G → A} (hv : IsGradedValuation 𝒜 v) {g : Additive G}
    {f : FreeAlgebra R (X × G)} (hf : f ∈ FreeAlgebra.gradedGrading R X G g) :
    FreeAlgebra.lift R v f ∈ 𝒜 g := by
  rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f, map_sum]
  refine Submodule.sum_mem (𝒜 g) fun w hw ↦ ?_
  have hw_ne : FreeAlgebra.wordCoeff f w ≠ 0 := by
    simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw
  have hdeg : Additive.ofMul (FreeMonoid.gradedWordDeg G (FreeMonoid.ofList w.toList)) = g := by
    rw [FreeMonoid.ofList_toList, hf w hw_ne, ofMul_toMul]
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hdeg ▸ lift_list_prod_map_ι_mem hv w.toList)

end GradedValuation

end GradedAlgebra

namespace FreeAlgebra

section LiftGradedAlgHom

variable {R X G A : Type*} [CommSemiring R] [DecidableEq G] [Monoid G]
  [Semiring A] [Algebra R A] (𝒜 : Additive G → Submodule R A) [GradedAlgebra 𝒜]

/-- Universal property of `FreeAlgebra R (X × G)` as the free $G$-graded associative `R`-algebra:
every graded valuation `v : X × G → A` lifts to a `GradedAlgHom`
`FreeAlgebra.gradedGrading R X G →ₐᵍ[R] 𝒜`. -/
def liftGradedAlgHom (v : X × G → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v) :
    gradedGrading R X G →ₐᵍ[R] 𝒜 where
  toAlgHom := FreeAlgebra.lift R v
  map_mem hf := GradedAlgebra.lift_mem_of_mem_gradedGrading hv hf

/-- Definitional characterization of `FreeAlgebra.liftGradedAlgHom`. -/
theorem liftGradedAlgHom_def (v : X × G → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v) :
    liftGradedAlgHom 𝒜 v hv =
      { toAlgHom := FreeAlgebra.lift R v
        map_mem := fun hf ↦ GradedAlgebra.lift_mem_of_mem_gradedGrading hv hf } := rfl

/-- The underlying `AlgHom` of `FreeAlgebra.liftGradedAlgHom 𝒜 v hv` is `FreeAlgebra.lift R v`. -/
@[simp, grind =]
theorem toAlgHom_liftGradedAlgHom (v : X × G → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v) :
    (liftGradedAlgHom 𝒜 v hv).toAlgHom = FreeAlgebra.lift R v := rfl

/-- Applying `FreeAlgebra.liftGradedAlgHom 𝒜 v hv` agrees with `FreeAlgebra.lift R v`. -/
@[simp, grind =]
theorem liftGradedAlgHom_apply (v : X × G → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v)
    (f : FreeAlgebra R (X × G)) :
    liftGradedAlgHom 𝒜 v hv f = FreeAlgebra.lift R v f := rfl

/-- Evaluating `FreeAlgebra.liftGradedAlgHom 𝒜 v hv` on generator `FreeAlgebra.ι R p` yields
`v p`. -/
@[grind =]
theorem liftGradedAlgHom_ι (v : X × G → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v)
    (p : X × G) :
    liftGradedAlgHom 𝒜 v hv (FreeAlgebra.ι R p) = v p :=
  FreeAlgebra.lift_ι_apply v p

/-- Two graded `R`-algebra homomorphisms out of `FreeAlgebra.gradedGrading R X G` are equal if they
agree on all generators `FreeAlgebra.ι R p`. -/
theorem gradedAlgHom_ext {φ ψ : gradedGrading R X G →ₐᵍ[R] 𝒜}
    (h : ∀ p : X × G, φ (FreeAlgebra.ι R p) = ψ (FreeAlgebra.ι R p)) : φ = ψ :=
  GradedAlgHom.coe_toAlgHom_injective (FreeAlgebra.hom_ext (funext h))

/-- Every graded `R`-algebra homomorphism `φ : gradedGrading R X G →ₐᵍ[R] 𝒜` is recovered by
lifting its restriction `φ ∘ FreeAlgebra.ι R`. -/
@[simp]
theorem liftGradedAlgHom_comp_ι (φ : gradedGrading R X G →ₐᵍ[R] 𝒜) :
    liftGradedAlgHom 𝒜 (φ ∘ FreeAlgebra.ι R)
      (fun x g ↦ GradedFunLike.map_mem φ (ι_mem_gradedGrading x g)) = φ :=
  gradedAlgHom_ext 𝒜 fun p ↦ liftGradedAlgHom_ι 𝒜 _ _ p

end LiftGradedAlgHom

end FreeAlgebra

/-! ### 2. Graded polynomial satisfaction, $T_G$-ideals, and support characterization -/

namespace GradedAlgebra

/-- An `Additive G`-indexed `R`-algebra grading `𝒜` **satisfies** a graded polynomial
`f : FreeAlgebra R (X × G)` if `FreeAlgebra.lift R v f = 0` for every graded valuation
`v : X × G → A`. -/
def SatisfiesGradedPoly (R : Type*) {X G A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : Additive G → Submodule R A) (f : FreeAlgebra R (X × G)) : Prop :=
  ∀ v : X × G → A, IsGradedValuation 𝒜 v → FreeAlgebra.lift R v f = 0

section SatisfiesGradedPolySemiring

variable {R X Y G A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] {𝒜 : Additive G → Submodule R A} {ℬ : Additive G → Submodule R B}

/-- Definitional equality expanding `GradedAlgebra.SatisfiesGradedPoly`. -/
theorem satisfiesGradedPoly_def (f : FreeAlgebra R (X × G)) :
    SatisfiesGradedPoly R 𝒜 f =
      ∀ v : X × G → A, IsGradedValuation 𝒜 v → FreeAlgebra.lift R v f = 0 := rfl

/-- Characterization of `GradedAlgebra.SatisfiesGradedPoly` as vanishing under all graded
valuations. -/
@[grind =]
theorem satisfiesGradedPoly_iff {f : FreeAlgebra R (X × G)} :
    SatisfiesGradedPoly R 𝒜 f ↔
      ∀ v : X × G → A, IsGradedValuation 𝒜 v → FreeAlgebra.lift R v f = 0 := Iff.rfl

/-- Every graded algebra satisfies the zero graded polynomial. -/
@[simp]
theorem satisfiesGradedPoly_zero : SatisfiesGradedPoly R 𝒜 (0 : FreeAlgebra R (X × G)) :=
  fun _ _ ↦ map_zero _

/-- Graded polynomial identities are closed under addition. -/
theorem SatisfiesGradedPoly.add {f g : FreeAlgebra R (X × G)}
    (hf : SatisfiesGradedPoly R 𝒜 f) (hg : SatisfiesGradedPoly R 𝒜 g) :
    SatisfiesGradedPoly R 𝒜 (f + g) :=
  fun v hv ↦ by rw [map_add, hf v hv, hg v hv, add_zero]

/-- Graded polynomial identities are closed under `R`-scalar multiplication. -/
theorem SatisfiesGradedPoly.smul (r : R) {f : FreeAlgebra R (X × G)}
    (hf : SatisfiesGradedPoly R 𝒜 f) :
    SatisfiesGradedPoly R 𝒜 (r • f) :=
  fun v hv ↦ by rw [map_smul, hf v hv, smul_zero]

/-- Graded polynomial identities absorb multiplication on the left. -/
theorem SatisfiesGradedPoly.mul_left (g : FreeAlgebra R (X × G)) {f : FreeAlgebra R (X × G)}
    (hf : SatisfiesGradedPoly R 𝒜 f) :
    SatisfiesGradedPoly R 𝒜 (g * f) :=
  fun v hv ↦ by rw [map_mul, hf v hv, mul_zero]

/-- Graded polynomial identities absorb multiplication on the right. -/
theorem SatisfiesGradedPoly.mul_right {f : FreeAlgebra R (X × G)}
    (hf : SatisfiesGradedPoly R 𝒜 f) (g : FreeAlgebra R (X × G)) :
    SatisfiesGradedPoly R 𝒜 (f * g) :=
  fun v hv ↦ by rw [map_mul, hf v hv, zero_mul]

/-- Graded polynomial identities are closed under every graded `R`-algebra homomorphism
`φ : FreeAlgebra.gradedGrading R X G →ₐᵍ[R] FreeAlgebra.gradedGrading R Y G`. -/
theorem SatisfiesGradedPoly.comp_gradedAlgHom [DecidableEq G] [Monoid G] [SetLike.GradedMonoid 𝒜]
    (φ : FreeAlgebra.gradedGrading R X G →ₐᵍ[R] FreeAlgebra.gradedGrading R Y G)
    {f : FreeAlgebra R (X × G)} (hf : SatisfiesGradedPoly R 𝒜 f) :
    SatisfiesGradedPoly R 𝒜 (φ f) := by
  intro v hv
  have hcomp : (FreeAlgebra.lift R v).comp φ.toAlgHom =
      FreeAlgebra.lift R ((FreeAlgebra.lift R v) ∘ φ ∘ FreeAlgebra.ι R) := by
    ext p; simp
  have hv' : IsGradedValuation 𝒜 ((FreeAlgebra.lift R v) ∘ φ ∘ FreeAlgebra.ι R) :=
    fun x g ↦ lift_mem_of_mem_gradedGrading hv
      (GradedFunLike.map_mem φ (FreeAlgebra.ι_mem_gradedGrading x g))
  change ((FreeAlgebra.lift R v).comp φ.toAlgHom) f = 0
  rw [hcomp]
  exact hf _ hv'

/-- Every homogeneous component of a graded polynomial identity of an internally graded algebra is
again a graded polynomial identity. -/
theorem SatisfiesGradedPoly.decompose [DecidableEq G] [Monoid G] [GradedAlgebra 𝒜]
    {f : FreeAlgebra R (X × G)} (hf : SatisfiesGradedPoly R 𝒜 f) (g : Additive G) :
    SatisfiesGradedPoly R 𝒜
      (DirectSum.decompose (FreeAlgebra.gradedGrading R X G) f g : FreeAlgebra R (X × G)) := by
  intro v hv
  let ψ : FreeAlgebra.gradedGrading R X G →ₐᵍ[R] 𝒜 := FreeAlgebra.liftGradedAlgHom 𝒜 v hv
  have hmap := map_directSumDecompose (FreeAlgebra.gradedGrading R X G) 𝒜 ψ (x := f) (i := g)
  change ψ (DirectSum.decompose (FreeAlgebra.gradedGrading R X G) f g) = 0
  rw [hmap]
  have hψf : ψ f = 0 := hf v hv
  rw [hψf, DirectSum.decompose_zero]
  rfl

/-- Surjective `GradedAlgHom` pushforward of graded polynomial satisfaction. -/
theorem SatisfiesGradedPoly.of_surjective [DecidableEq G] [Monoid G]
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →ₐᵍ[R] ℬ) (hφ : Function.Surjective φ)
    {f : FreeAlgebra R (X × G)} (hf : SatisfiesGradedPoly R 𝒜 f) :
    SatisfiesGradedPoly R ℬ f := by
  intro vB hvB
  have hsurj : ∀ p : X × G, ∃ a ∈ 𝒜 (Additive.ofMul p.2), φ a = vB p := by
    intro p
    obtain ⟨x, hx⟩ := hφ (vB p)
    refine ⟨DirectSum.decompose 𝒜 x (Additive.ofMul p.2), SetLike.coe_mem _, ?_⟩
    rw [map_directSumDecompose 𝒜 ℬ φ, hx, DirectSum.decompose_of_mem_same ℬ (hvB p.1 p.2)]
  choose vA hvA_mem hvA_eq using hsurj
  have hcomp : φ.toAlgHom.comp (FreeAlgebra.lift R vA) = FreeAlgebra.lift R vB := by
    ext p; simpa using hvA_eq p
  rw [← hcomp, AlgHom.comp_apply, hf vA (fun x g ↦ hvA_mem (x, g)), map_zero]

/-- Injective `GradedAlgHom` reflection of graded polynomial satisfaction. -/
theorem SatisfiesGradedPoly.of_injective [DecidableEq G] [Monoid G]
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →ₐᵍ[R] ℬ) (hφ : Function.Injective φ)
    {f : FreeAlgebra R (X × G)} (hf : SatisfiesGradedPoly R ℬ f) :
    SatisfiesGradedPoly R 𝒜 f := by
  intro vA hvA
  apply hφ
  have hcomp : φ.toAlgHom.comp (FreeAlgebra.lift R vA) = FreeAlgebra.lift R (φ ∘ vA) := by
    ext p; simp
  rw [map_zero, ← GradedAlgHom.coe_toAlgHom, ← AlgHom.comp_apply, hcomp]
  exact hf (φ ∘ vA) (fun x g ↦ GradedFunLike.map_mem φ (hvA x g))

/-- Graded polynomial satisfaction is invariant under `GradedAlgEquiv`. -/
theorem _root_.GradedAlgEquiv.satisfiesGradedPoly_iff [DecidableEq G] [Monoid G]
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : 𝒜 ≃ₐᵍ[R] ℬ) {f : FreeAlgebra R (X × G)} :
    SatisfiesGradedPoly R 𝒜 f ↔ SatisfiesGradedPoly R ℬ f :=
  ⟨fun h ↦ h.of_surjective e.toGradedAlgHom e.surjective,
   fun h ↦ h.of_injective e.toGradedAlgHom e.injective⟩

/-- Support test at semiring level: the component `𝒜 (Additive.ofMul g)` is trivial if and only if
the degree-`g` generator `FreeAlgebra.ι R (x, g)` is a graded polynomial identity of `𝒜`. -/
theorem grade_eq_bot_iff_satisfiesGradedPoly_ι (x : X) (g : G) :
    𝒜 (Additive.ofMul g) = ⊥ ↔ SatisfiesGradedPoly R 𝒜 (FreeAlgebra.ι R (x, g)) := by
  constructor
  · intro hbot v hv
    rw [FreeAlgebra.lift_ι_apply]
    have hmem : v (x, g) ∈ 𝒜 (Additive.ofMul g) := hv x g
    rwa [hbot, Submodule.mem_bot] at hmem
  · intro hsat
    rw [Submodule.eq_bot_iff]
    intro a ha
    classical
    let v : X × G → A := fun p ↦ if p = (x, g) then a else 0
    have hv : IsGradedValuation 𝒜 v := by
      intro y h
      by_cases hp : (y, h) = (x, g)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simpa [v] using ha
      · simp [v, hp]
    simpa [v] using hsat v hv

end SatisfiesGradedPolySemiring

section SatisfiesGradedPolyRing

variable {R X G A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : Additive G → Submodule R A}

/-- Graded polynomial identities over a ring are closed under negation. -/
theorem SatisfiesGradedPoly.neg {f : FreeAlgebra R (X × G)} (hf : SatisfiesGradedPoly R 𝒜 f) :
    SatisfiesGradedPoly R 𝒜 (-f) :=
  fun v hv ↦ by rw [map_neg, hf v hv, neg_zero]

/-- Graded polynomial identities over a ring are closed under subtraction. -/
theorem SatisfiesGradedPoly.sub {f g : FreeAlgebra R (X × G)}
    (hf : SatisfiesGradedPoly R 𝒜 f) (hg : SatisfiesGradedPoly R 𝒜 g) :
    SatisfiesGradedPoly R 𝒜 (f - g) :=
  fun v hv ↦ by rw [map_sub, hf v hv, hg v hv, sub_zero]

end SatisfiesGradedPolyRing

/-- The **$T_G$-ideal** `GradedAlgebra.gradedTIdeal R X 𝒜 : TwoSidedIdeal (FreeAlgebra R (X × G))`
of all $G$-graded polynomial identities in variables `X × G` satisfied by `𝒜`. -/
def gradedTIdeal (R X : Type*) {G A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : Additive G → Submodule R A) : TwoSidedIdeal (FreeAlgebra R (X × G)) :=
  TwoSidedIdeal.mk'
    {f : FreeAlgebra R (X × G) | SatisfiesGradedPoly R 𝒜 f}
    satisfiesGradedPoly_zero
    (fun hf hg ↦ hf.add hg)
    (fun hf ↦ hf.neg)
    (fun hf ↦ hf.mul_left _)
    (fun hf ↦ hf.mul_right _)

section GradedTIdealBasic

variable {R X G A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : Additive G → Submodule R A} {ℬ : Additive G → Submodule R B}

/-- Set-level characterization of `GradedAlgebra.gradedTIdeal R X 𝒜`. -/
theorem gradedTIdeal_def :
    (gradedTIdeal R X 𝒜 : Set (FreeAlgebra R (X × G))) =
      {f : FreeAlgebra R (X × G) | SatisfiesGradedPoly R 𝒜 f} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership in `GradedAlgebra.gradedTIdeal R X 𝒜` is equivalent to
`GradedAlgebra.SatisfiesGradedPoly R 𝒜 f`. -/
@[simp, grind =]
theorem mem_gradedTIdeal_iff {f : FreeAlgebra R (X × G)} :
    f ∈ gradedTIdeal R X 𝒜 ↔ SatisfiesGradedPoly R 𝒜 f := by
  simp [gradedTIdeal]

/-- Membership in `(GradedAlgebra.gradedTIdeal R X 𝒜).asIdeal` is equivalent to
`GradedAlgebra.SatisfiesGradedPoly R 𝒜 f`. -/
theorem mem_asIdeal_gradedTIdeal_iff {f : FreeAlgebra R (X × G)} :
    f ∈ (gradedTIdeal R X 𝒜).asIdeal ↔ SatisfiesGradedPoly R 𝒜 f := by
  simp

/-- Graded $T_G$-ideals are invariant under `GradedAlgEquiv`. -/
theorem _root_.GradedAlgEquiv.gradedTIdeal_eq [DecidableEq G] [Monoid G]
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : 𝒜 ≃ₐᵍ[R] ℬ) :
    gradedTIdeal R X 𝒜 = gradedTIdeal R X ℬ := by
  ext f
  simp [e.satisfiesGradedPoly_iff]

/-- Support characterization via graded $T_G$-ideals: `𝒜 (Additive.ofMul g) = ⊥` if and only if
`FreeAlgebra.ι R (x, g) ∈ gradedTIdeal R X 𝒜`. -/
theorem grade_eq_bot_iff_ι_mem_gradedTIdeal (x : X) (g : G) :
    𝒜 (Additive.ofMul g) = ⊥ ↔ FreeAlgebra.ι R (x, g) ∈ gradedTIdeal R X 𝒜 := by
  rw [mem_gradedTIdeal_iff, grade_eq_bot_iff_satisfiesGradedPoly_ι]

/-- Equal graded $T_G$-ideals on any nonempty variable alphabet `X` force equal grading supports. -/
theorem grade_eq_bot_iff_of_gradedTIdeal_eq [Nonempty X]
    (h : gradedTIdeal R X 𝒜 = gradedTIdeal R X ℬ) (g : Additive G) :
    𝒜 g = ⊥ ↔ ℬ g = ⊥ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h𝒜 := grade_eq_bot_iff_ι_mem_gradedTIdeal (R := R) (𝒜 := 𝒜) x (Additive.toMul g)
  have hℬ := grade_eq_bot_iff_ι_mem_gradedTIdeal (R := R) (𝒜 := ℬ) x (Additive.toMul g)
  rw [ofMul_toMul] at h𝒜 hℬ
  rw [h𝒜, hℬ, h]

end GradedTIdealBasic

end GradedAlgebra

namespace FreeAlgebra

section IsGradedTIdeal

variable {R X G : Type*} [CommRing R] [DecidableEq G] [Monoid G]

/-- A two-sided ideal `I : TwoSidedIdeal (FreeAlgebra R (X × G))` is a **$T_G$-ideal** if it is
homogeneous for `FreeAlgebra.gradedGrading R X G` and invariant under every graded `R`-algebra
endomorphism of `FreeAlgebra.gradedGrading R X G`. -/
def IsGradedTIdeal (I : TwoSidedIdeal (FreeAlgebra R (X × G))) : Prop :=
  DirectSum.SetLike.IsHomogeneous (gradedGrading R X G) I ∧
    ∀ φ : gradedGrading R X G →ₐᵍ[R] gradedGrading R X G, ∀ f ∈ I, φ f ∈ I

/-- Definitional equality expanding `FreeAlgebra.IsGradedTIdeal`. -/
theorem isGradedTIdeal_def (I : TwoSidedIdeal (FreeAlgebra R (X × G))) :
    IsGradedTIdeal I =
      (DirectSum.SetLike.IsHomogeneous (gradedGrading R X G) I ∧
        ∀ φ : gradedGrading R X G →ₐᵍ[R] gradedGrading R X G, ∀ f ∈ I, φ f ∈ I) := rfl

/-- Characterization of `FreeAlgebra.IsGradedTIdeal`. -/
@[grind =]
theorem isGradedTIdeal_iff {I : TwoSidedIdeal (FreeAlgebra R (X × G))} :
    IsGradedTIdeal I ↔
      DirectSum.SetLike.IsHomogeneous (gradedGrading R X G) I ∧
        ∀ φ : gradedGrading R X G →ₐᵍ[R] gradedGrading R X G, ∀ f ∈ I, φ f ∈ I := Iff.rfl

/-- Every $T_G$-ideal is homogeneous for `FreeAlgebra.gradedGrading R X G`. -/
theorem IsGradedTIdeal.isHomogeneous {I : TwoSidedIdeal (FreeAlgebra R (X × G))}
    (hI : IsGradedTIdeal I) : DirectSum.SetLike.IsHomogeneous (gradedGrading R X G) I := hI.1

/-- Every $T_G$-ideal is invariant under graded `R`-algebra endomorphisms. -/
theorem IsGradedTIdeal.map_mem {I : TwoSidedIdeal (FreeAlgebra R (X × G))}
    (hI : IsGradedTIdeal I) (φ : gradedGrading R X G →ₐᵍ[R] gradedGrading R X G)
    {f : FreeAlgebra R (X × G)} (hf : f ∈ I) : φ f ∈ I := hI.2 φ f hf

/-- The zero two-sided ideal `⊥` is a $T_G$-ideal. -/
@[simp]
theorem isGradedTIdeal_bot : IsGradedTIdeal (⊥ : TwoSidedIdeal (FreeAlgebra R (X × G))) := by
  refine ⟨fun g f hf ↦ ?_, fun φ f hf ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_bot] at hf ⊢
    rw [hf, DirectSum.decompose_zero]
    rfl
  · rw [TwoSidedIdeal.mem_bot] at hf ⊢
    rw [hf, map_zero]

/-- The full two-sided ideal `⊤` is a $T_G$-ideal. -/
@[simp]
theorem isGradedTIdeal_top : IsGradedTIdeal (⊤ : TwoSidedIdeal (FreeAlgebra R (X × G))) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- Arbitrary intersections `sInf S` of $T_G$-ideals are $T_G$-ideals. -/
theorem IsGradedTIdeal.sInf {S : Set (TwoSidedIdeal (FreeAlgebra R (X × G)))}
    (hS : ∀ I ∈ S, IsGradedTIdeal I) : IsGradedTIdeal (sInf S) := by
  refine ⟨fun g f hf ↦ ?_, fun φ f hf ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_sInf] at hf ⊢
    exact fun I hI ↦ (hS I hI).1 g (hf I hI)
  · rw [TwoSidedIdeal.mem_sInf] at hf ⊢
    exact fun I hI ↦ (hS I hI).2 φ f (hf I hI)

/-- Indexed intersections `⨅ i, I i` of $T_G$-ideals are $T_G$-ideals. -/
theorem IsGradedTIdeal.iInf {ι : Type*} {I : ι → TwoSidedIdeal (FreeAlgebra R (X × G))}
    (hI : ∀ i, IsGradedTIdeal (I i)) : IsGradedTIdeal (⨅ i, I i) := by
  refine ⟨fun g f hf ↦ ?_, fun φ f hf ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_iInf] at hf ⊢
    exact fun i ↦ (hI i).1 g (hf i)
  · rw [TwoSidedIdeal.mem_iInf] at hf ⊢
    exact fun i ↦ (hI i).2 φ f (hf i)

end IsGradedTIdeal

end FreeAlgebra

namespace GradedAlgebra

/-- For every internally `Additive G`-graded `R`-algebra `𝒜`, `gradedTIdeal R X 𝒜` is a $T_G$-ideal
(both homogeneous and invariant under all graded endomorphisms of `FreeAlgebra R (X × G)`). -/
theorem isGradedTIdeal_gradedTIdeal {R X G A : Type*} [CommRing R] [DecidableEq G] [Monoid G]
    [Ring A] [Algebra R A] {𝒜 : Additive G → Submodule R A} [GradedAlgebra 𝒜] :
    FreeAlgebra.IsGradedTIdeal (gradedTIdeal R X 𝒜) :=
  ⟨fun g _ hf ↦ mem_gradedTIdeal_iff.mpr ((mem_gradedTIdeal_iff.mp hf).decompose g),
   fun φ _ hf ↦ mem_gradedTIdeal_iff.mpr ((mem_gradedTIdeal_iff.mp hf).comp_gradedAlgHom φ)⟩

end GradedAlgebra

/-! ### 3. Bridges to ordinary identities of `𝒜 0` and `A`, and product formulas -/

namespace FreeAlgebra

section NeutralAndSumEmbeddings

variable (R X G : Type*) [CommSemiring R]

/-- The canonical `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] FreeAlgebra R (X × G)` sending
each ordinary indeterminate `x` to the neutral-degree graded indeterminate `(x, 1)`. -/
def embedNeutral [One G] : FreeAlgebra R X →ₐ[R] FreeAlgebra R (X × G) :=
  FreeAlgebra.rename (fun x ↦ (x, (1 : G)))

/-- Definitional characterization of `FreeAlgebra.embedNeutral`. -/
theorem embedNeutral_def [One G] :
    embedNeutral R X G = FreeAlgebra.rename (fun x ↦ (x, (1 : G))) := rfl

/-- `FreeAlgebra.embedNeutral` sends `FreeAlgebra.ι R x` to `FreeAlgebra.ι R (x, 1)`. -/
@[simp, grind =]
theorem embedNeutral_ι [One G] (x : X) :
    embedNeutral R X G (FreeAlgebra.ι R x) = FreeAlgebra.ι R (x, (1 : G)) := by
  simp [embedNeutral]

/-- Evaluating `FreeAlgebra.lift R v` on `embedNeutral R X G f` evaluates `f` at `x ↦ v (x, 1)`. -/
@[simp, grind =]
theorem lift_embedNeutral [One G] {A : Type*} [Semiring A] [Algebra R A]
    (v : X × G → A) (f : FreeAlgebra R X) :
    FreeAlgebra.lift R v (embedNeutral R X G f) =
      FreeAlgebra.lift R (fun x ↦ v (x, (1 : G))) f := by
  simp [embedNeutral, Function.comp_def]

/-- Every polynomial in the image of `FreeAlgebra.embedNeutral R X G` is homogeneous of
degree `0`. -/
theorem embedNeutral_mem_gradedGrading_zero [Monoid G] (f : FreeAlgebra R X) :
    embedNeutral R X G f ∈ gradedGrading R X G 0 := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (SetLike.one_mem_graded (gradedGrading R X G))
  | grade1 x =>
    rw [embedNeutral_ι]
    simpa [ofMul_one] using ι_mem_gradedGrading (R := R) (X := X) (G := G) x 1
  | mul a b ha hb =>
    rw [map_mul]
    simpa only [zero_add] using SetLike.GradedMul.mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- The `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] FreeAlgebra R (X × G)` replacing each
ordinary indeterminate `x` by the finite homogeneous sum `∑ g ∈ S, FreeAlgebra.ι R (x, g)`. -/
def sumOverFinset {G : Type*} (S : Finset G) : FreeAlgebra R X →ₐ[R] FreeAlgebra R (X × G) :=
  FreeAlgebra.lift R fun x ↦ ∑ g ∈ S, FreeAlgebra.ι R (x, g)

/-- Definitional characterization of `FreeAlgebra.sumOverFinset`. -/
theorem sumOverFinset_def {G : Type*} (S : Finset G) :
    sumOverFinset R X S = FreeAlgebra.lift R (fun x ↦ ∑ g ∈ S, FreeAlgebra.ι R (x, g)) := rfl

/-- `FreeAlgebra.sumOverFinset` maps `FreeAlgebra.ι R x` to `∑ g ∈ S, FreeAlgebra.ι R (x, g)`. -/
@[simp, grind =]
theorem sumOverFinset_ι {G : Type*} (S : Finset G) (x : X) :
    sumOverFinset R X S (FreeAlgebra.ι R x) = ∑ g ∈ S, FreeAlgebra.ι R (x, g) := by
  simp [sumOverFinset]

/-- Evaluating `FreeAlgebra.lift R v` on `sumOverFinset R X S f` evaluates `f` at
`x ↦ ∑ g ∈ S, v (x, g)`. -/
@[simp, grind =]
theorem lift_sumOverFinset {G A : Type*} [Semiring A] [Algebra R A]
    (S : Finset G) (v : X × G → A) (f : FreeAlgebra R X) :
    FreeAlgebra.lift R v (sumOverFinset R X S f) =
      FreeAlgebra.lift R (fun x ↦ ∑ g ∈ S, v (x, g)) f := by
  have hcomp : (FreeAlgebra.lift R v).comp (sumOverFinset R X S) =
      FreeAlgebra.lift R (fun x ↦ ∑ g ∈ S, v (x, g)) := by
    ext x; simp [sumOverFinset]
  exact DFunLike.congr_fun hcomp f

end NeutralAndSumEmbeddings

end FreeAlgebra

namespace GradedAlgebra

section SumOverFinsetLift

variable {R X G A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : Additive G → Submodule R A}

/-- Any ordinary polynomial identity of `A` lifts via `FreeAlgebra.sumOverFinset R X S` to a
graded polynomial identity of `𝒜` for every finite subset `S : Finset G`. -/
theorem satisfiesGradedPoly_sumOverFinset_of_satisfiesPoly (S : Finset G) {f : FreeAlgebra R X}
    (hf : Algebra.SatisfiesPoly R A f) :
    SatisfiesGradedPoly R 𝒜 (FreeAlgebra.sumOverFinset R X S f) := by
  intro v _
  rw [FreeAlgebra.lift_sumOverFinset]
  exact hf (fun x ↦ ∑ g ∈ S, v (x, g))

end SumOverFinsetLift

section OrdinaryBridges

variable {R X G A B : Type*} [CommSemiring R] [Monoid G]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : Additive G → Submodule R A} {ℬ : Additive G → Submodule R B}

private def gradeZeroValAlgHom [SetLike.GradedMonoid 𝒜] : ↥(𝒜 0) →ₐ[R] A where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem gradeZeroValAlgHom_apply [SetLike.GradedMonoid 𝒜] (a : ↥(𝒜 0)) :
    gradeZeroValAlgHom (𝒜 := 𝒜) a = (a : A) := rfl

/-- Neutral-variable graded polynomial identities of `𝒜` coincide with ordinary polynomial
identities of the degree-`0` subalgebra `𝒜 0`. -/
theorem satisfiesGradedPoly_embedNeutral_iff [SetLike.GradedMonoid 𝒜] {f : FreeAlgebra R X} :
    SatisfiesGradedPoly R 𝒜 (FreeAlgebra.embedNeutral R X G f) ↔
      Algebra.SatisfiesPoly R (𝒜 0) f := by
  constructor
  · intro h v₀
    classical
    let v : X × G → A := fun p ↦ if p.2 = 1 then (v₀ p.1 : A) else 0
    have hv : IsGradedValuation 𝒜 v := by
      intro x g
      by_cases hg : g = 1
      · subst hg
        simp only [v, ↓reduceIte, ofMul_one]
        exact (v₀ x).property
      · simp [v, hg]
    have hcomp : (gradeZeroValAlgHom (𝒜 := 𝒜)).comp (FreeAlgebra.lift R v₀) =
        FreeAlgebra.lift R (fun x ↦ v (x, (1 : G))) := by
      ext x
      simp [gradeZeroValAlgHom_apply, v]
    have hval := h v hv
    rw [FreeAlgebra.lift_embedNeutral, ← hcomp, AlgHom.comp_apply] at hval
    exact Subtype.val_injective hval
  · intro h v hv
    rw [FreeAlgebra.lift_embedNeutral]
    let v₀ : X → 𝒜 0 := fun x ↦ ⟨v (x, 1), by simpa [ofMul_one] using hv x 1⟩
    have hcomp : (gradeZeroValAlgHom (𝒜 := 𝒜)).comp (FreeAlgebra.lift R v₀) =
        FreeAlgebra.lift R (fun x ↦ v (x, (1 : G))) := by
      ext x
      simp [gradeZeroValAlgHom_apply, v₀]
    rw [← hcomp, AlgHom.comp_apply, h v₀, map_zero]

/-- When a finite set `S : Finset G` covers the grading support of `𝒜`, an ordinary polynomial `f`
is satisfied by `A` if and only if `FreeAlgebra.sumOverFinset R X S f` is a graded polynomial
identity of `𝒜`. -/
theorem satisfiesGradedPoly_sumOverFinset_iff [DecidableEq G] [GradedAlgebra 𝒜]
    {S : Finset G} (hS : ∀ g : G, 𝒜 (Additive.ofMul g) ≠ ⊥ → g ∈ S) {f : FreeAlgebra R X} :
    SatisfiesGradedPoly R 𝒜 (FreeAlgebra.sumOverFinset R X S f) ↔
      Algebra.SatisfiesPoly R A f := by
  refine ⟨fun h v ↦ ?_, satisfiesGradedPoly_sumOverFinset_of_satisfiesPoly S⟩
  classical
  let vG : X × G → A := fun p ↦ (DirectSum.decompose 𝒜 (v p.1) (Additive.ofMul p.2) : A)
  have hvG : IsGradedValuation 𝒜 vG := fun x g ↦ SetLike.coe_mem _
  have hsum : (fun x ↦ ∑ g ∈ S, vG (x, g)) = v := by
    ext x
    have hsub : (DirectSum.decompose 𝒜 (v x)).support ⊆ S.image Additive.ofMul := by
      intro i hi
      have hne : (DirectSum.decompose 𝒜 (v x) i : A) ≠ 0 := by
        simpa [Submodule.coe_eq_zero] using DFinsupp.mem_support_iff.mp hi
      have hbot : 𝒜 (Additive.ofMul (Additive.toMul i)) ≠ ⊥ := by
        intro hbot
        rw [ofMul_toMul] at hbot
        exact hne ((Submodule.eq_bot_iff _).mp hbot _ (DirectSum.decompose 𝒜 (v x) i).property)
      exact Finset.mem_image.mpr ⟨Additive.toMul i, hS _ hbot, ofMul_toMul i⟩
    calc
      ∑ g ∈ S, vG (x, g)
        = ∑ i ∈ S.image Additive.ofMul, (DirectSum.decompose 𝒜 (v x) i : A) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ Additive.ofMul.injective h)]
      _ = ∑ i ∈ (DirectSum.decompose 𝒜 (v x)).support, (DirectSum.decompose 𝒜 (v x) i : A) := by
            symm
            refine Finset.sum_subset hsub fun i _ hi ↦ ?_
            simpa [Submodule.coe_eq_zero] using DFinsupp.notMem_support_iff.mp hi
      _ = v x := DirectSum.sum_support_decompose 𝒜 (v x)
  have hval := h vG hvG
  rwa [FreeAlgebra.lift_sumOverFinset, hsum] at hval

private theorem exists_finset_lift_eq (f : FreeAlgebra R X) :
    ∃ V : Finset X, ∀ (v₁ v₂ : X → B), (∀ x ∈ V, v₁ x = v₂ x) →
      FreeAlgebra.lift R v₁ f = FreeAlgebra.lift R v₂ f := by
  classical
  induction f using FreeAlgebra.induction with
  | grade0 r => exact ⟨∅, fun _ _ _ ↦ by simp⟩
  | grade1 x =>
    exact ⟨{x}, fun v₁ v₂ h ↦ by simpa using h x (Finset.mem_singleton_self x)⟩
  | add a b ha hb =>
    obtain ⟨Va, hVa⟩ := ha
    obtain ⟨Vb, hVb⟩ := hb
    refine ⟨Va ∪ Vb, fun v₁ v₂ h ↦ ?_⟩
    rw [map_add, map_add,
      hVa v₁ v₂ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      hVb v₁ v₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | mul a b ha hb =>
    obtain ⟨Va, hVa⟩ := ha
    obtain ⟨Vb, hVb⟩ := hb
    refine ⟨Va ∪ Vb, fun v₁ v₂ h ↦ ?_⟩
    rw [map_mul, map_mul,
      hVa v₁ v₂ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      hVb v₁ v₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]

/-- Monotonicity of ordinary polynomial satisfaction under graded polynomial satisfaction:
if every graded polynomial identity of `𝒜` is satisfied by an internally graded algebra `ℬ`,
then every ordinary polynomial identity of `A` is satisfied by `B` (for arbitrary alphabets and
supports). -/
theorem satisfiesPoly_of_satisfiesGradedPoly_le [DecidableEq G] [GradedAlgebra ℬ]
    (h : ∀ p : FreeAlgebra R (X × G), SatisfiesGradedPoly R 𝒜 p → SatisfiesGradedPoly R ℬ p)
    {f : FreeAlgebra R X} (hf : Algebra.SatisfiesPoly R A f) :
    Algebra.SatisfiesPoly R B f := by
  classical
  intro v
  obtain ⟨V, hV⟩ := exists_finset_lift_eq (R := R) (B := B) f
  let v' : X → B := fun x ↦ if x ∈ V then v x else 0
  have hv_eq : FreeAlgebra.lift R v f = FreeAlgebra.lift R v' f :=
    hV v v' fun x hx ↦ by simp [v', hx]
  let S : Finset G :=
    (V.biUnion fun x ↦ (DirectSum.decompose ℬ (v x)).support).image Additive.toMul
  let vG : X × G → B := fun p ↦ (DirectSum.decompose ℬ (v' p.1) (Additive.ofMul p.2) : B)
  have hvG : IsGradedValuation ℬ vG := fun x g ↦ SetLike.coe_mem _
  have hsum : (fun x ↦ ∑ g ∈ S, vG (x, g)) = v' := by
    ext x
    by_cases hx : x ∈ V
    · have hsub : (DirectSum.decompose ℬ (v' x)).support ⊆ S.image Additive.ofMul := by
        intro i hi
        have hi' : i ∈ (DirectSum.decompose ℬ (v x)).support := by simpa [v', hx] using hi
        refine Finset.mem_image.mpr ⟨Additive.toMul i, ?_, ofMul_toMul i⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hx, hi'⟩, rfl⟩
      calc
        ∑ g ∈ S, vG (x, g)
          = ∑ i ∈ S.image Additive.ofMul, (DirectSum.decompose ℬ (v' x) i : B) := by
              rw [Finset.sum_image (fun _ _ _ _ heq ↦ Additive.ofMul.injective heq)]
        _ = ∑ i ∈ (DirectSum.decompose ℬ (v' x)).support, (DirectSum.decompose ℬ (v' x) i : B) := by
              symm
              refine Finset.sum_subset hsub fun i _ hi ↦ ?_
              simpa [Submodule.coe_eq_zero] using DFinsupp.notMem_support_iff.mp hi
        _ = v' x := DirectSum.sum_support_decompose ℬ (v' x)
    · simp [vG, v', hx]
  have hsatA : SatisfiesGradedPoly R 𝒜 (FreeAlgebra.sumOverFinset R X S f) :=
    satisfiesGradedPoly_sumOverFinset_of_satisfiesPoly S hf
  have hsatB := h _ hsatA vG hvG
  rw [FreeAlgebra.lift_sumOverFinset, hsum] at hsatB
  exact hv_eq.trans hsatB

end OrdinaryBridges

section OrdinaryBridgesRing

variable {R X G A B : Type*} [CommRing R] [Monoid G]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : Additive G → Submodule R A} {ℬ : Additive G → Submodule R B}

/-- Equal graded $T_G$-ideals imply equal ordinary $T$-ideals of the degree-`0` subalgebras
`𝒜 0` and `ℬ 0`. -/
theorem tIdeal_gradeZero_eq_of_gradedTIdeal_eq [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (h : gradedTIdeal R X 𝒜 = gradedTIdeal R X ℬ) :
    Algebra.tIdeal R X (𝒜 0) = Algebra.tIdeal R X (ℬ 0) := by
  ext f
  simp only [Algebra.mem_tIdeal_iff, ← satisfiesGradedPoly_embedNeutral_iff (G := G),
    ← mem_gradedTIdeal_iff, h]

/-- Inclusion of graded $T_G$-ideals descends to inclusion of ordinary $T$-ideals of the
underlying algebras. -/
theorem tIdeal_le_of_gradedTIdeal_le [DecidableEq G] [GradedAlgebra ℬ]
    (h : gradedTIdeal R X 𝒜 ≤ gradedTIdeal R X ℬ) :
    Algebra.tIdeal R X A ≤ Algebra.tIdeal R X B := by
  intro f hf
  rw [Algebra.mem_tIdeal_iff] at hf ⊢
  exact satisfiesPoly_of_satisfiesGradedPoly_le (𝒜 := 𝒜) (ℬ := ℬ)
    (fun p hp ↦ mem_gradedTIdeal_iff.mp (h (mem_gradedTIdeal_iff.mpr hp))) hf

/-- Equal graded $T_G$-ideals of internally `Additive G`-graded algebras imply equal ordinary
$T$-ideals of the underlying algebras (unconditionally for arbitrary alphabets and supports). -/
theorem tIdeal_eq_of_gradedTIdeal_eq [DecidableEq G] [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (h : gradedTIdeal R X 𝒜 = gradedTIdeal R X ℬ) :
    Algebra.tIdeal R X A = Algebra.tIdeal R X B :=
  le_antisymm (tIdeal_le_of_gradedTIdeal_le h.le) (tIdeal_le_of_gradedTIdeal_le h.symm.le)

end OrdinaryBridgesRing

end GradedAlgebra

namespace Algebra

section TIdealFormulas

variable {R X A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The verbal $T$-ideal of an indexed direct product equals the infimum of the verbal $T$-ideals
of the factors. -/
theorem tIdeal_pi_eq_iInf {ι : Type*} (C : ι → Type*) [∀ i, Ring (C i)]
    [∀ i, Algebra R (C i)] :
    tIdeal R X (∀ i : ι, C i) = ⨅ i : ι, tIdeal R X (C i) := by
  ext f
  simp [TwoSidedIdeal.mem_iInf]

/-- The verbal $T$-ideal of a binary direct product `A × B` equals the infimum
`tIdeal R X A ⊓ tIdeal R X B`. -/
theorem tIdeal_prod_eq_inf :
    tIdeal R X (A × B) = tIdeal R X A ⊓ tIdeal R X B := by
  ext f
  simp [TwoSidedIdeal.mem_inf]

/-- Surjective `AlgHom` pushforward yields inclusion of verbal $T$-ideals. -/
theorem tIdeal_le_of_surjective (φ : A →ₐ[R] B) (hφ : Function.Surjective φ) :
    tIdeal R X A ≤ tIdeal R X B :=
  fun _ hf ↦ mem_tIdeal_iff.mpr ((mem_tIdeal_iff.mp hf).of_surjective φ hφ)

/-- Injective `AlgHom` reflection yields inclusion of verbal $T$-ideals. -/
theorem tIdeal_le_of_injective (φ : A →ₐ[R] B) (hφ : Function.Injective φ) :
    tIdeal R X B ≤ tIdeal R X A :=
  fun _ hf ↦ mem_tIdeal_iff.mpr ((mem_tIdeal_iff.mp hf).of_injective φ hφ)

/-- Verbal $T$-ideals are invariant under `R`-algebra equivalence. -/
theorem tIdeal_eq_of_algEquiv (e : A ≃ₐ[R] B) :
    tIdeal R X A = tIdeal R X B := by
  ext f
  simp [e.satisfiesPoly_iff]

end TIdealFormulas

end Algebra

/-! ### 4. Graded valuation extension and neutral-plus-variable substitution helpers -/

namespace GradedAlgebra

section GradedSubstitutionHelpers

variable {R X Y G A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : Additive G → Submodule R A}

/-- Extending any partial assignment along an injective indexing `idx : ι → X × G` into the
matching homogeneous components `𝒜 (Additive.ofMul (idx i).2)` by `0` outside the range yields a
graded valuation on `𝒜`. -/
theorem exists_isGradedValuation_of_injective {ι : Type*} {idx : ι → X × G}
    (hidx : Function.Injective idx) (val : ι → A)
    (hval : ∀ i : ι, val i ∈ 𝒜 (Additive.ofMul (idx i).2)) :
    ∃ v : X × G → A, IsGradedValuation 𝒜 v ∧ ∀ i : ι, v (idx i) = val i := by
  classical
  refine ⟨fun p ↦ if h : ∃ i, idx i = p then val h.choose else 0, ?_, ?_⟩
  · intro x g
    dsimp only
    split_ifs with h
    · have hval' := hval h.choose
      have hdeg : (idx h.choose).2 = g := congrArg Prod.snd h.choose_spec
      rwa [hdeg] at hval'
    · exact Submodule.zero_mem _
  · intro i
    have hex : ∃ j, idx j = idx i := ⟨i, rfl⟩
    dsimp only
    simp only [hex, ↓reduceDIte]
    exact congrArg val (hidx hex.choose_spec)

/-- Given an injective embedding `k : Y → X` of neutral-degree variables and a disjoint graded
variable `(n, g)` (with `∀ y, (k y, 1) ≠ (n, g)`), any neutral valuation `v₀ : Y → 𝒜 0` and
homogeneous element `a ∈ 𝒜 (Additive.ofMul g)` extend simultaneously to a graded valuation on
`𝒜`. -/
theorem exists_isGradedValuation_neutral_and_var [Monoid G] {k : Y → X}
    (hk : Function.Injective k) {n : X} {g : G} (hn : ∀ y : Y, (k y, (1 : G)) ≠ (n, g))
    (v₀ : Y → 𝒜 0) {a : A} (ha : a ∈ 𝒜 (Additive.ofMul g)) :
    ∃ v : X × G → A,
      IsGradedValuation 𝒜 v ∧ (∀ y : Y, v (k y, 1) = (v₀ y : A)) ∧ v (n, g) = a := by
  let idx : Option Y → X × G := fun o ↦ Option.casesOn o (n, g) fun y ↦ (k y, (1 : G))
  have hidx : Function.Injective idx := by
    rintro (_ | y₁) (_ | y₂) h
    · rfl
    · exact absurd h.symm (hn y₂)
    · exact absurd h (hn y₁)
    · exact congrArg some (hk (congrArg Prod.fst h))
  let val : Option Y → A := fun o ↦ Option.casesOn o a fun y ↦ (v₀ y : A)
  have hval : ∀ o : Option Y, val o ∈ 𝒜 (Additive.ofMul (idx o).2) := by
    rintro (_ | y)
    · exact ha
    · simp only [idx, val, ofMul_one]
      exact (v₀ y).property
  obtain ⟨v, hv, hveq⟩ := exists_isGradedValuation_of_injective hidx val hval
  exact ⟨v, hv, fun y ↦ hveq (some y), hveq none⟩

/-- Evaluating a neutral-embedded polynomial `FreeAlgebra.rename (fun y ↦ (k y, 1)) F` under a
graded valuation `v` agrees with evaluating `F` in `𝒜 0` at `y ↦ ⟨v (k y, 1), _⟩`. -/
theorem lift_rename_neutral_eq_gradeZero [Monoid G] [SetLike.GradedMonoid 𝒜]
    (k : Y → X) (F : FreeAlgebra R Y) {v : X × G → A} (hv : IsGradedValuation 𝒜 v) :
    FreeAlgebra.lift R v (FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F) =
      (FreeAlgebra.lift R (fun y ↦ (⟨v (k y, 1), by
        simpa [ofMul_one] using hv (k y) 1⟩ : 𝒜 0)) F : A) := by
  rw [FreeAlgebra.lift_rename_apply]
  let v₀ : Y → 𝒜 0 := fun y ↦ ⟨v (k y, 1), by simpa [ofMul_one] using hv (k y) 1⟩
  have hcomp : (gradeZeroValAlgHom (𝒜 := 𝒜)).comp (FreeAlgebra.lift R v₀) =
      FreeAlgebra.lift R (v ∘ fun y ↦ (k y, (1 : G))) := by
    ext y
    simp [gradeZeroValAlgHom_apply, v₀]
  exact (DFunLike.congr_fun hcomp F).symm

/-- General two-argument graded identity test: combining a neutral-embedded polynomial
`FreeAlgebra.rename (fun y ↦ (k y, 1)) F` with a disjoint graded variable `FreeAlgebra.ι R (n, g)`
via any `P : FreeAlgebra R (Fin 2)` yields a graded identity of `𝒜` if and only if `P` vanishes on
all pairs `(FreeAlgebra.lift R v₀ F, a)` with `v₀ : Y → 𝒜 0` and `a : 𝒜 (Additive.ofMul g)`. -/
theorem satisfiesGradedPoly_lift_pair_rename_neutral_ι_iff [Monoid G] [SetLike.GradedMonoid 𝒜]
    {k : Y → X} (hk : Function.Injective k) {n : X} {g : G}
    (hn : ∀ y : Y, (k y, (1 : G)) ≠ (n, g))
    (F : FreeAlgebra R Y) (P : FreeAlgebra R (Fin 2)) :
    SatisfiesGradedPoly R 𝒜
        (FreeAlgebra.lift R ![FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F,
          FreeAlgebra.ι R (n, g)] P) ↔
      ∀ (v₀ : Y → 𝒜 0) (a : 𝒜 (Additive.ofMul g)),
        FreeAlgebra.lift R ![(FreeAlgebra.lift R v₀ F : A), (a : A)] P = 0 := by
  have heval : ∀ (v : X × G → A) (hv : IsGradedValuation 𝒜 v),
      FreeAlgebra.lift R v
          (FreeAlgebra.lift R ![FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F,
            FreeAlgebra.ι R (n, g)] P) =
        FreeAlgebra.lift R
          ![(FreeAlgebra.lift R (fun y ↦ (⟨v (k y, 1), by
              simpa [ofMul_one] using hv (k y) 1⟩ : 𝒜 0)) F : A),
            v (n, g)] P := by
    intro v hv
    have hcomp : (FreeAlgebra.lift R v).comp
          (FreeAlgebra.lift R ![FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F,
            FreeAlgebra.ι R (n, g)]) =
        FreeAlgebra.lift R
          ![(FreeAlgebra.lift R (fun y ↦ (⟨v (k y, 1), by
              simpa [ofMul_one] using hv (k y) 1⟩ : 𝒜 0)) F : A),
            v (n, g)] := by
      ext i
      fin_cases i
      · simp [lift_rename_neutral_eq_gradeZero k F hv]
      · simp
    exact DFunLike.congr_fun hcomp P
  constructor
  · intro hsat v₀ a
    obtain ⟨v, hv, hvk, hvn⟩ := exists_isGradedValuation_neutral_and_var hk hn v₀ a.property
    have h0 := hsat v hv
    rw [heval v hv] at h0
    have hv₀ : (fun y ↦ (⟨v (k y, 1), by
        simpa [ofMul_one] using hv (k y) 1⟩ : 𝒜 0)) = v₀ :=
      funext fun y ↦ Subtype.ext (hvk y)
    rwa [hv₀, hvn] at h0
  · intro hall v hv
    rw [heval v hv]
    exact hall (fun y ↦ ⟨v (k y, 1), by simpa [ofMul_one] using hv (k y) 1⟩)
      ⟨v (n, g), hv n g⟩

/-- Product graded identity test for
`FreeAlgebra.rename (fun y ↦ (k y, 1)) F * FreeAlgebra.ι R (n, g)`. -/
theorem satisfiesGradedPoly_rename_neutral_mul_ι_iff [Monoid G] [SetLike.GradedMonoid 𝒜]
    {k : Y → X} (hk : Function.Injective k) {n : X} {g : G}
    (hn : ∀ y : Y, (k y, (1 : G)) ≠ (n, g)) (F : FreeAlgebra R Y) :
    SatisfiesGradedPoly R 𝒜
        (FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F * FreeAlgebra.ι R (n, g)) ↔
      ∀ (v₀ : Y → 𝒜 0) (a : 𝒜 (Additive.ofMul g)),
        (FreeAlgebra.lift R v₀ F : A) * (a : A) = 0 := by
  have hiff := satisfiesGradedPoly_lift_pair_rename_neutral_ι_iff (𝒜 := 𝒜) hk hn F
    (FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1)
  simpa only [map_mul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using hiff

end GradedSubstitutionHelpers

section GradedSubstitutionHelpersRing

variable {R X Y G A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : Additive G → Submodule R A}

/-- Commutator graded identity test for
`[FreeAlgebra.rename (fun y ↦ (k y, 1)) F, FreeAlgebra.ι R (n, g)]`. -/
theorem satisfiesGradedPoly_commutator_rename_neutral_ι_iff [Monoid G] [SetLike.GradedMonoid 𝒜]
    {k : Y → X} (hk : Function.Injective k) {n : X} {g : G}
    (hn : ∀ y : Y, (k y, (1 : G)) ≠ (n, g)) (F : FreeAlgebra R Y) :
    SatisfiesGradedPoly R 𝒜
        (FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F * FreeAlgebra.ι R (n, g) -
          FreeAlgebra.ι R (n, g) * FreeAlgebra.rename (fun y ↦ (k y, (1 : G))) F) ↔
      ∀ (v₀ : Y → 𝒜 0) (a : 𝒜 (Additive.ofMul g)),
        (FreeAlgebra.lift R v₀ F : A) * (a : A) = (a : A) * (FreeAlgebra.lift R v₀ F : A) := by
  have hiff := satisfiesGradedPoly_lift_pair_rename_neutral_ι_iff (𝒜 := 𝒜) hk hn F
    (FreeAlgebra.commutatorPoly R)
  simpa [FreeAlgebra.commutatorPoly_def, sub_eq_zero] using hiff

end GradedSubstitutionHelpersRing

/-! ### 5. Trivial `Unit`-grading and `[Nontrivial]` witnesses -/

section UnitGrading

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The trivial `Additive Unit`-grading on any `R`-algebra `A`, placing all of `A` in the unique
degree `0 : Additive Unit`. -/
def unitGrading : Additive Unit → Submodule R A :=
  fun _ ↦ ⊤

/-- Definitional characterization of `GradedAlgebra.unitGrading`. -/
theorem unitGrading_def : unitGrading R A = fun _ ↦ ⊤ := rfl

/-- Every homogeneous component of `GradedAlgebra.unitGrading R A` is `⊤`. -/
@[simp, grind =]
theorem unitGrading_apply (g : Additive Unit) : unitGrading R A g = ⊤ := rfl

/-- Multiplicative grading instance `SetLike.GradedMonoid` on `GradedAlgebra.unitGrading`. -/
instance instSetLikeGradedMonoidUnitGrading :
    SetLike.GradedMonoid (unitGrading R A) where
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top

/-- Internal `Additive Unit`-graded algebra structure for `GradedAlgebra.unitGrading R A`. -/
instance instGradedAlgebraUnitGrading : GradedAlgebra (unitGrading R A) :=
  GradedAlgebra.ofAlgHom (unitGrading R A)
    ({ toFun := fun a ↦ DirectSum.of (fun g ↦ unitGrading R A g) 0 ⟨a, Submodule.mem_top⟩
       map_one' := rfl
       map_mul' := fun _ _ ↦ by
         rw [DirectSum.of_mul_of]
         exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_zero 0).symm rfl)
       map_zero' := map_zero _
       map_add' := fun a b ↦
         map_add (DirectSum.of (fun g ↦ unitGrading R A g) 0) ⟨a, Submodule.mem_top⟩
           ⟨b, Submodule.mem_top⟩
       commutes' := fun r ↦ by
         rw [Algebra.algebraMap_eq_smul_one (A := ⨁ i : Additive Unit, unitGrading R A i)]
         have h1 : (1 : ⨁ i : Additive Unit, unitGrading R A i) =
             DirectSum.of (fun g ↦ unitGrading R A g) 0 ⟨1, Submodule.mem_top⟩ := rfl
         rw [h1, ← DirectSum.of_smul R (0 : Additive Unit)]
         congr 1
         apply Subtype.ext
         exact Algebra.algebraMap_eq_smul_one r } :
      A →ₐ[R] ⨁ g : Additive Unit, unitGrading R A g)
    (AlgHom.ext fun a ↦ DirectSum.coeAlgHom_of (unitGrading R A) 0 ⟨a, Submodule.mem_top⟩)
    (fun g x ↦ DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (Subsingleton.elim 0 g) rfl))

end UnitGrading

section Witnesses

/-- Positive graded-identity witness on a nontrivial ring: `ℤ` with its trivial `Unit`-grading
satisfies the graded commutator polynomial $[x_{0,1}, x_{1,1}]$. -/
theorem satisfiesGradedPoly_commutator_int :
    SatisfiesGradedPoly ℤ (unitGrading ℤ ℤ)
      (FreeAlgebra.ι ℤ ((0 : Fin 2), ()) * FreeAlgebra.ι ℤ (1, ()) -
        FreeAlgebra.ι ℤ (1, ()) * FreeAlgebra.ι ℤ (0, ())) := by
  intro v _
  simp [mul_comm]

/-- Positive $T_G$-ideal witness on a nontrivial ring: `gradedTIdeal ℤ (Fin 2) (unitGrading ℤ ℤ)` is
a $T_G$-ideal of `FreeAlgebra ℤ (Fin 2 × Unit)`. -/
theorem isGradedTIdeal_gradedTIdeal_int :
    FreeAlgebra.IsGradedTIdeal (gradedTIdeal ℤ (Fin 2) (unitGrading ℤ ℤ)) :=
  isGradedTIdeal_gradedTIdeal

/-- Negative graded-identity witness on a nontrivial ring: `Matrix (Fin 2) (Fin 2) ℤ` with its
trivial `Unit`-grading does not satisfy the graded commutator polynomial $[x_{0,1}, x_{1,1}]$. -/
theorem not_satisfiesGradedPoly_commutator_matrix_fin_two :
    ¬ SatisfiesGradedPoly ℤ (unitGrading ℤ (Matrix (Fin 2) (Fin 2) ℤ))
        (FreeAlgebra.ι ℤ ((0 : Fin 2), ()) * FreeAlgebra.ι ℤ (1, ()) -
          FreeAlgebra.ι ℤ (1, ()) * FreeAlgebra.ι ℤ (0, ())) := by
  intro hsat
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let v : Fin 2 × Unit → Matrix (Fin 2) (Fin 2) ℤ := fun p ↦ if p.1 = 0 then e01 else e10
  have hv : IsGradedValuation (unitGrading ℤ (Matrix (Fin 2) (Fin 2) ℤ)) v :=
    fun _ _ ↦ Submodule.mem_top
  have hzero := hsat v hv
  have h00 : (FreeAlgebra.lift ℤ v
      (FreeAlgebra.ι ℤ ((0 : Fin 2), ()) * FreeAlgebra.ι ℤ (1, ()) -
        FreeAlgebra.ι ℤ (1, ()) * FreeAlgebra.ι ℤ (0, ()))) 0 0 = 0 :=
    congrFun (congrFun hzero 0) 0
  simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, v, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    e01, e10, Matrix.of_apply] at h00
  norm_num at h00

/-- Positive graded-valuation witness on a nontrivial free graded algebra. -/
theorem isGradedValuation_ι_int :
    IsGradedValuation (FreeAlgebra.gradedGrading ℤ (Fin 2) (Multiplicative ℤ))
      (FreeAlgebra.ι ℤ) :=
  isGradedValuation_ι

/-- Negative graded-valuation witness on a nontrivial free graded algebra: the constant valuation
`1` is not a graded valuation for `FreeAlgebra.gradedGrading ℤ (Fin 2) (Multiplicative ℤ)`. -/
theorem not_isGradedValuation_const_one_multiplicative_int :
    ¬ IsGradedValuation (FreeAlgebra.gradedGrading ℤ (Fin 2) (Multiplicative ℤ))
        (fun _ : Fin 2 × Multiplicative ℤ ↦ (1 : FreeAlgebra ℤ (Fin 2 × Multiplicative ℤ))) := by
  intro hv
  have hmem := hv (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ))
  have h1 : FreeAlgebra.wordCoeff (1 : FreeAlgebra ℤ (Fin 2 × Multiplicative ℤ)) 1 ≠ 0 := by
    simp
  have hdeg := hmem 1 h1
  rw [map_one, toMul_ofMul] at hdeg
  have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd hdeg
  exact zero_ne_one h01

end Witnesses

end GradedAlgebra

namespace FreeAlgebra

/-- Non-$T_G$-ideal witness: the two-sided ideal of `FreeAlgebra ℤ (Fin 2 × Unit)` generated by
`FreeAlgebra.ι ℤ (0, ())` is not invariant under swapping `(0, ())` and `(1, ())`, hence is not a
$T_G$-ideal. -/
theorem not_isGradedTIdeal_span_ι_fin_two_unit :
    ¬ IsGradedTIdeal (TwoSidedIdeal.span {FreeAlgebra.ι ℤ ((0 : Fin 2), ())}) := by
  intro hT
  let I : TwoSidedIdeal (FreeAlgebra ℤ (Fin 2 × Unit)) :=
    TwoSidedIdeal.span {FreeAlgebra.ι ℤ ((0 : Fin 2), ())}
  let swapFun : Fin 2 × Unit → FreeAlgebra ℤ (Fin 2 × Unit) :=
    fun p ↦ FreeAlgebra.ι ℤ (if p.1 = 0 then 1 else 0, p.2)
  have hswapVal : GradedAlgebra.IsGradedValuation (gradedGrading ℤ (Fin 2) Unit) swapFun :=
    fun x g ↦ ι_mem_gradedGrading (if x = 0 then 1 else 0) g
  let swap : gradedGrading ℤ (Fin 2) Unit →ₐᵍ[ℤ] gradedGrading ℤ (Fin 2) Unit :=
    liftGradedAlgHom (gradedGrading ℤ (Fin 2) Unit) swapFun hswapVal
  have h0_mem : FreeAlgebra.ι ℤ ((0 : Fin 2), ()) ∈ I :=
    TwoSidedIdeal.subset_span (Set.mem_singleton _)
  have hswap0 : swap (FreeAlgebra.ι ℤ ((0 : Fin 2), ())) = FreeAlgebra.ι ℤ ((1 : Fin 2), ()) := by
    simp [swap, swapFun]
  have h1_mem : FreeAlgebra.ι ℤ ((1 : Fin 2), ()) ∈ I :=
    hswap0 ▸ hT.map_mem swap h0_mem
  let ev : FreeAlgebra ℤ (Fin 2 × Unit) →+* ℤ :=
    (FreeAlgebra.lift ℤ (fun p : Fin 2 × Unit ↦ if p.1 = 0 then (0 : ℤ) else 1)).toRingHom
  have hle : I ≤ TwoSidedIdeal.ker ev := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    simp [ev]
  have h1_ker : ev (FreeAlgebra.ι ℤ ((1 : Fin 2), ())) = 0 :=
    (TwoSidedIdeal.mem_ker ev).mp (hle h1_mem)
  simp [ev] at h1_ker

end FreeAlgebra
