module

public import PaperLib.Algebra.NonAssociative.MockPoisson.PowerSeries
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.Variety

/-!
# Anti-Commutative Anti-Associative Algebras, Anti-Zinbiel Commutators, and Free Models

Coordinate-free theory of anti-commutative anti-associative bilinear multiplications
`M : A →ₗ[R] A →ₗ[R] A` over commutative rings `R`, Remm's nilpotency theorem `A_*^4 = 0` when
`2` is invertible (together with a `ZMod 2` sharpness witness), the Adashev–Kaygorodov
anti-Zinbiel commutator construction, the explicit 7-dimensional model `freeACA3Mul`, the
universal free anti-commutative anti-associative algebra `FreeACAAlg R ι`, and uniqueness of
7-dimensional anti-commutative anti-associative algebras with `A_*^3 ≠ 0`.

## Main definitions

- `PaperLib.LinearMap.IsAntiCommAntiAssoc`, `PaperLib.LinearMap.IsAntiZinbielMul`: predicates
  for anti-commutative anti-associative and anti-Zinbiel bilinear multiplications.
- `PaperLib.LinearMap.freeACA3Mul`, `PaperLib.LinearMap.freeACA3GradingDeriv`: explicit
  7-dimensional anti-commutative anti-associative multiplication on `Fin 7 → R` and its
  degree grading derivation.
- `PaperLib.LinearMap.acaIdeal`, `PaperLib.LinearMap.FreeACAAlg`,
  `PaperLib.LinearMap.FreeACAAlg.mul`, `PaperLib.LinearMap.FreeACAAlg.of`,
  `PaperLib.LinearMap.FreeACAAlg.lift`, `PaperLib.LinearMap.FreeACAAlg.threeEquivModel`:
  universal free anti-commutative anti-associative `R`-algebra and its 3-generator model.

## Main results

- `PaperLib.LinearMap.IsAntiCommAntiAssoc.restrict`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.quotient`,
  `PaperLib.LinearMap.isAntiCommAntiAssoc_iff_satisfiesIdentities_acaAssoc`: subalgebra
  restriction, ideal quotient, and variety characterization.
- `PaperLib.LinearMap.IsAntiCommAntiAssoc.triple_cycle`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.two_nsmul_quad_eq_zero`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.quad_eq_zero`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.mul_triple_eq_zero`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.double_eq_zero`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.powerSeries_three_eq_span_triple`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.powerSeries_four_eq_bot`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.powerSeries_eq_bot_of_four_le`: triple symmetries
  and Remm's nilpotency theorem `A_*^4 = 0` when `2` is invertible.
- `PaperLib.LinearMap.IsAntiZinbielMul.right_antiComm`,
  `PaperLib.LinearMap.IsAntiZinbielMul.isAntiCommAntiAssoc_commBracket`,
  `PaperLib.LinearMap.IsBilDeriv.commBracket`: Adashev–Kaygorodov commutator theorem and
  derivation preservation.
- `PaperLib.LinearMap.isAntiCommAntiAssoc_freeACA3Mul`,
  `PaperLib.LinearMap.isBilDeriv_freeACA3Mul_gradingDeriv`,
  `PaperLib.LinearMap.powerSeries_freeACA3Mul_three_ne_bot`,
  `PaperLib.LinearMap.isAntiCommAntiAssoc_freeACAAlg`,
  `PaperLib.LinearMap.FreeACAAlg.hom_ext`, `PaperLib.LinearMap.FreeACAAlg.finrank_fin_three`,
  `PaperLib.LinearMap.IsAntiCommAntiAssoc.exists_linearEquiv_freeACAAlg_fin_three`: universal
  property, dimension `7` for 3 generators, and dimension-7 uniqueness.
- `PaperLib.LinearMap.isAntiCommAntiAssoc_mul_zmod_two`,
  `PaperLib.LinearMap.powerSeries_mul_zmod_two_four_ne_bot`: characteristic-2 sharpness witness.

## References

- D. Burde and A. Fialowski, *Jacobi–Jordan algebras*, Linear Algebra Appl. 459 (2014), 586–594,
  DOI `10.1016/j.laa.2014.07.034`.
- L. M. Camacho, I. Kaygorodov, V. Lopatkin, and M. A. M. Salim, *The variety of dual mock-Lie
  algebras*, Communications in Mathematics (2020), DOI `10.2478/cm-2020-0019`.
- P. Zusmanovich, *Special and exceptional mock-Lie algebras*, Linear Algebra Appl. 518 (2017),
  79–96, DOI `10.1016/j.laa.2016.12.029`.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer (2012),
  DOI `10.1007/978-3-642-30362-3`.
* Zafar Normatov, *Generalized Mock-Poisson Algebras: Constructions and Structural Properties*,
  arXiv:2610.23143 (2026) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.LinearMap

/-! ### 1. Anti-commutative anti-associative bilinear products and variety bridge -/

section AntiCommAntiAssoc

variable {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]

/-- A bilinear product `M : A →ₗ[R] A →ₗ[R] A` is *anti-commutative and anti-associative* if
`M x y = -M y x` and `M (M x y) z = -M x (M y z)` for all `x, y, z : A`. -/
def IsAntiCommAntiAssoc (M : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, M x y = -M y x) ∧ (∀ x y z : A, M (M x y) z = -M x (M y z))

/-- Definitional unfolding of `PaperLib.LinearMap.IsAntiCommAntiAssoc`. -/
theorem isAntiCommAntiAssoc_def (M : A →ₗ[R] A →ₗ[R] A) :
    IsAntiCommAntiAssoc M =
      ((∀ x y : A, M x y = -M y x) ∧ (∀ x y z : A, M (M x y) z = -M x (M y z))) := by rfl

/-- Characterization of `PaperLib.LinearMap.IsAntiCommAntiAssoc`. -/
@[grind =]
theorem isAntiCommAntiAssoc_iff {M : A →ₗ[R] A →ₗ[R] A} :
    IsAntiCommAntiAssoc M ↔
      (∀ x y : A, M x y = -M y x) ∧ (∀ x y z : A, M (M x y) z = -M x (M y z)) := by rfl

/-- Anti-commutativity `M x y = -M y x` from `PaperLib.LinearMap.IsAntiCommAntiAssoc`. -/
theorem IsAntiCommAntiAssoc.antiComm {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiCommAntiAssoc M) (x y : A) : M x y = -M y x := h.1 x y

/-- Anti-associativity `M (M x y) z = -M x (M y z)` from
`PaperLib.LinearMap.IsAntiCommAntiAssoc`. -/
theorem IsAntiCommAntiAssoc.antiAssoc {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiCommAntiAssoc M) (x y z : A) : M (M x y) z = -M x (M y z) := h.2 x y z

/-- The zero bilinear product is anti-commutative and anti-associative. -/
theorem isAntiCommAntiAssoc_zero : IsAntiCommAntiAssoc (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

end AntiCommAntiAssoc

section RingBridge

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Restriction of an anti-commutative anti-associative product to a bilinear subalgebra remains
anti-commutative and anti-associative. -/
theorem IsAntiCommAntiAssoc.restrict {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiCommAntiAssoc M) {S : Submodule R A} (hS : IsBilSubalg M S) :
    IsAntiCommAntiAssoc (restrictBil M hS) := by
  refine ⟨fun x y ↦ Subtype.ext ?_, fun x y z ↦ Subtype.ext ?_⟩
  · simp only [restrictBil_apply, Submodule.coe_neg]
    exact h.antiComm x.val y.val
  · simp only [restrictBil_apply, Submodule.coe_neg]
    exact h.antiAssoc x.val y.val z.val

/-- Quotient of an anti-commutative anti-associative product by a bilinear ideal remains
anti-commutative and anti-associative. -/
theorem IsAntiCommAntiAssoc.quotient {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiCommAntiAssoc M) {I : Submodule R A} (hI : IsBilIdeal M I) :
    IsAntiCommAntiAssoc (quotientBil M hI) := by
  refine ⟨fun q₁ q₂ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    simp only [quotientBil_mk, ← Submodule.Quotient.mk_neg]
    exact congrArg Submodule.Quotient.mk (h.antiComm x y)
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
    simp only [quotientBil_mk, ← Submodule.Quotient.mk_neg]
    exact congrArg Submodule.Quotient.mk (h.antiAssoc x y z)

/-- `IsAntiCommAntiAssoc M` is equivalent to `LinearMap.BilinAlg M` satisfying the variety
identities `acaAssocIdentities R`. -/
theorem isAntiCommAntiAssoc_iff_satisfiesIdentities_acaAssoc (M : A →ₗ[R] A →ₗ[R] A) :
    IsAntiCommAntiAssoc M ↔
      FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities
        (FreeNonUnitalNonAssocAlgebra.acaAssocIdentities R) (LinearMap.BilinAlg M) := by
  rw [FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_acaAssocIdentities_iff,
    isAntiCommAntiAssoc_iff]
  constructor
  · rintro ⟨hac, haa⟩
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · ext
      simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
        LinearMap.BilinAlg.zero_val, hac x.val y.val, neg_add_cancel]
    · ext
      simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
        LinearMap.BilinAlg.zero_val, haa x.val y.val z.val, add_neg_cancel]
  · rintro ⟨hac, haa⟩
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · have h := congrArg LinearMap.BilinAlg.val
        (hac (LinearMap.toBilinAlg M x) (LinearMap.toBilinAlg M y))
      simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
        LinearMap.toBilinAlg_val, LinearMap.BilinAlg.zero_val] at h
      exact eq_neg_of_add_eq_zero_left h
    · have h := congrArg LinearMap.BilinAlg.val
        (haa (LinearMap.toBilinAlg M x) (LinearMap.toBilinAlg M y) (LinearMap.toBilinAlg M z))
      simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
        LinearMap.toBilinAlg_val, LinearMap.BilinAlg.zero_val] at h
      exact eq_neg_of_add_eq_zero_right h

end RingBridge

/-! ### 2. Triple symmetries and Remm's nilpotency theorem -/

private lemma eq_zero_of_two_nsmul_eq_zero (R : Type*) {A : Type*} [CommSemiring R]
    [Invertible (2 : R)] [AddCommGroup A] [Module R A] {x : A} (hx : (2 : ℕ) • x = 0) :
    x = 0 := by
  have h2x : (2 : R) • x = 0 := by simpa [two_smul, two_nsmul] using hx
  calc
    x = (⅟(2 : R) * 2) • x := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • (2 : R) • x := mul_smul _ _ _
    _ = 0 := by rw [h2x, smul_zero]

section TripleAndRemm

variable {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]
variable {M : A →ₗ[R] A →ₗ[R] A}

/-- Cyclic symmetry of triple products: `M (M x y) z = M (M y z) x`. -/
theorem IsAntiCommAntiAssoc.triple_cycle (h : IsAntiCommAntiAssoc M) (x y z : A) :
    M (M x y) z = M (M y z) x := by
  rw [h.antiAssoc x y z, h.antiComm x (M y z), neg_neg]

/-- Left-pair antisymmetry of triple products: `M (M x y) z = -M (M y x) z`. -/
theorem IsAntiCommAntiAssoc.triple_swap_left (h : IsAntiCommAntiAssoc M) (x y z : A) :
    M (M x y) z = -M (M y x) z := by
  rw [h.antiComm x y, map_neg, LinearMap.neg_apply]

/-- Right-pair antisymmetry of triple products: `M (M x y) z = -M (M x z) y`. -/
theorem IsAntiCommAntiAssoc.triple_swap_right (h : IsAntiCommAntiAssoc M) (x y z : A) :
    M (M x y) z = -M (M x z) y := by
  rw [h.antiAssoc x y z, h.antiComm y z, map_neg, neg_neg, h.antiAssoc x z y, neg_neg]

/-- Characteristic-free 2-torsion of fourfold products in any anti-associative product:
`(2 : ℕ) • M (M (M a b) c) d = 0`. -/
theorem IsAntiCommAntiAssoc.two_nsmul_quad_eq_zero (h : IsAntiCommAntiAssoc M)
    (a b c d : A) : (2 : ℕ) • M (M (M a b) c) d = 0 := by
  have h1 : M (M (M a b) c) d = -M (M a b) (M c d) := h.antiAssoc (M a b) c d
  have h2 : M (M (M a b) c) d = M (M a b) (M c d) := by
    calc
      M (M (M a b) c) d = M (-M a (M b c)) d := by rw [h.antiAssoc a b c]
      _ = -M (M a (M b c)) d := by rw [map_neg, LinearMap.neg_apply]
      _ = M a (M (M b c) d) := by rw [h.antiAssoc a (M b c) d, neg_neg]
      _ = M a (-M b (M c d)) := by rw [h.antiAssoc b c d]
      _ = -M a (M b (M c d)) := by rw [map_neg]
      _ = M (M a b) (M c d) := (h.antiAssoc a b (M c d)).symm
  rw [two_nsmul]
  nth_rw 1 [h1]
  rw [h2, neg_add_cancel]

section InvertibleTwo

variable [Invertible (2 : R)]

/-- When `2` is invertible in `R`, every square vanishes: `M x x = 0`. -/
theorem IsAntiCommAntiAssoc.self_mul_self (h : IsAntiCommAntiAssoc M) (x : A) :
    M x x = 0 := by
  refine eq_zero_of_two_nsmul_eq_zero R ?_
  rw [two_nsmul]
  nth_rw 1 [h.antiComm x x]
  exact neg_add_cancel _

/-- When `2` is invertible in `R`, `M (M x x) y = 0`. -/
theorem IsAntiCommAntiAssoc.triple_self_left (h : IsAntiCommAntiAssoc M) (x y : A) :
    M (M x x) y = 0 := by
  rw [h.self_mul_self x, map_zero, LinearMap.zero_apply]

/-- When `2` is invertible in `R`, `x = y` implies `M (M x y) z = 0`. -/
theorem IsAntiCommAntiAssoc.triple_eq_zero_of_eq_left_mid (h : IsAntiCommAntiAssoc M)
    {x y : A} (hxy : x = y) (z : A) : M (M x y) z = 0 := by
  subst hxy; exact h.triple_self_left x z

/-- When `2` is invertible in `R`, `x = z` implies `M (M x y) z = 0`. -/
theorem IsAntiCommAntiAssoc.triple_eq_zero_of_eq_left_right (h : IsAntiCommAntiAssoc M)
    {x z : A} (hxz : x = z) (y : A) : M (M x y) z = 0 := by
  subst hxz; rw [h.triple_swap_right x y x, h.triple_self_left x y, neg_zero]

/-- When `2` is invertible in `R`, `y = z` implies `M (M x y) z = 0`. -/
theorem IsAntiCommAntiAssoc.triple_eq_zero_of_eq_mid_right (h : IsAntiCommAntiAssoc M)
    {y z : A} (hyz : y = z) (x : A) : M (M x y) z = 0 := by
  subst hyz; rw [h.antiAssoc x y y, h.self_mul_self y, map_zero, neg_zero]

/-- **Remm's fourfold vanishing theorem**: when `2` is invertible in `R`,
`M (M (M a b) c) d = 0`. -/
theorem IsAntiCommAntiAssoc.quad_eq_zero (h : IsAntiCommAntiAssoc M) (a b c d : A) :
    M (M (M a b) c) d = 0 :=
  eq_zero_of_two_nsmul_eq_zero R (h.two_nsmul_quad_eq_zero a b c d)

/-- When `2` is invertible in `R`, `M a (M (M b c) d) = 0`. -/
theorem IsAntiCommAntiAssoc.mul_triple_eq_zero (h : IsAntiCommAntiAssoc M) (a b c d : A) :
    M a (M (M b c) d) = 0 := by
  have h1 : M a (M (M b c) d) = M (M (M a b) c) d := by
    calc
      M a (M (M b c) d) = -M (M a (M b c)) d := by rw [h.antiAssoc a (M b c) d, neg_neg]
      _ = -M (-M (M a b) c) d := by rw [h.antiAssoc a b c, neg_neg]
      _ = M (M (M a b) c) d := by rw [map_neg, LinearMap.neg_apply, neg_neg]
  rw [h1, h.quad_eq_zero]

/-- When `2` is invertible in `R`, `M (M a b) (M c d) = 0`. -/
theorem IsAntiCommAntiAssoc.double_eq_zero (h : IsAntiCommAntiAssoc M) (a b c d : A) :
    M (M a b) (M c d) = 0 := by
  have h1 : M (M a b) (M c d) = -M (M (M a b) c) d := by
    rw [h.antiAssoc (M a b) c d, neg_neg]
  rw [h1, h.quad_eq_zero, neg_zero]

private lemma mul_left_mul_eq_zero (h : IsAntiCommAntiAssoc M) (a b : A) :
    M a (M a b) = 0 ∧ M b (M a b) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← neg_neg (M a (M a b)), ← h.antiAssoc a a b, h.triple_self_left a b, neg_zero]
  · rw [h.antiComm b (M a b), h.triple_eq_zero_of_eq_mid_right rfl a, neg_zero]

private lemma mul_mul_mul_right_eq_zero (h : IsAntiCommAntiAssoc M) (a b c d : A) :
    M (M a (M b c)) d = 0 := by
  rw [h.triple_cycle a (M b c) d, h.quad_eq_zero]

end InvertibleTwo

end TripleAndRemm

section PowerSeriesVanishing

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable {M : A →ₗ[R] A →ₗ[R] A}

/-- In any anti-commutative anti-associative algebra, `powerSeries M 3` equals the span of
left-associated triple products `M (M x y) w`. -/
theorem IsAntiCommAntiAssoc.powerSeries_three_eq_span_triple (h : IsAntiCommAntiAssoc M) :
    powerSeries M 3 = Submodule.span R {z : A | ∃ x y w : A, M (M x y) w = z} := by
  let S : Submodule R A := Submodule.span R {z : A | ∃ x y w : A, M (M x y) w = z}
  refine le_antisymm ?_ ?_
  · rw [powerSeries_three_eq_sup]
    refine sup_le ?_ ?_
    · rw [Submodule.map₂_le]
      intro x _ v hv
      rw [powerSeries_two_eq_span_image2] at hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨y, _, w, _, rfl⟩ := hu
        rw [← neg_neg (M x (M y w)), ← h.antiAssoc x y w]
        exact S.neg_mem (Submodule.subset_span ⟨x, y, w, rfl⟩)
      | zero => rw [map_zero]; exact S.zero_mem
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add]; exact S.add_mem ih₁ ih₂
      | smul r u _ ih => rw [map_smul]; exact S.smul_mem r ih
    · rw [Submodule.map₂_le]
      intro u hu w _
      rw [powerSeries_two_eq_span_image2] at hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x, _, y, _, rfl⟩ := hv
        exact Submodule.subset_span ⟨x, y, w, rfl⟩
      | zero => rw [map_zero, LinearMap.zero_apply]; exact S.zero_mem
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        rw [map_add, LinearMap.add_apply]; exact S.add_mem ih₁ ih₂
      | smul r v _ ih =>
        rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem r ih
  · rw [Submodule.span_le]
    rintro _ ⟨x, y, w, rfl⟩
    have hxy : M x y ∈ powerSeries M 2 :=
      apply_mem_powerSeries_add le_rfl le_rfl
        (by rw [powerSeries_one]; exact Submodule.mem_top)
        (by rw [powerSeries_one]; exact Submodule.mem_top)
    exact apply_mem_powerSeries_add (by omega : 1 ≤ 2) le_rfl hxy
      (by rw [powerSeries_one]; exact Submodule.mem_top)

/-- **Remm's nilpotency theorem (`A_*^4 = 0`)**: when `2` is invertible in `R`, the fourth
power-series ideal `powerSeries M 4` vanishes. -/
theorem IsAntiCommAntiAssoc.powerSeries_four_eq_bot [Invertible (2 : R)]
    (h : IsAntiCommAntiAssoc M) : powerSeries M 4 = ⊥ := by
  rw [powerSeries_eq_iSup M (by omega : 2 ≤ 4), eq_bot_iff]
  refine iSup₂_le fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · rw [powerSeries_one, show 4 - 1 = 3 by rfl, h.powerSeries_three_eq_span_triple,
      Submodule.map₂_le]
    intro a _ z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, c, d, rfl⟩ := hw
      rw [Submodule.mem_bot]
      exact h.mul_triple_eq_zero a b c d
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
    | smul r u _ ihu => rw [map_smul]; exact Submodule.smul_mem _ r ihu
  · rw [show 4 - 2 = 2 by rfl, powerSeries_two_eq_span_image2, Submodule.map₂_le]
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, _, b, _, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨c, _, d, _, rfl⟩ := hy
        rw [Submodule.mem_bot]
        exact h.double_eq_zero a b c d
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r u₁ _ ih₁ => rw [map_smul]; exact Submodule.smul_mem _ r ih₁
    | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r u₁ _ ih₁ =>
      rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ih₁
  · rw [show 4 - 3 = 1 by rfl, powerSeries_one, h.powerSeries_three_eq_span_triple,
      Submodule.map₂_le]
    intro z hz d _
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, b, c, rfl⟩ := hw
      rw [Submodule.mem_bot]
      exact h.quad_eq_zero a b c d
    | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add u v _ _ ihu ihv =>
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ihu ihv
    | smul r u _ ihu =>
      rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ihu

/-- Every power-series term `powerSeries M n` for `4 ≤ n` vanishes when `2` is invertible. -/
theorem IsAntiCommAntiAssoc.powerSeries_eq_bot_of_four_le [Invertible (2 : R)]
    (h : IsAntiCommAntiAssoc M) {n : ℕ} (hn : 4 ≤ n) : powerSeries M n = ⊥ :=
  powerSeries_eq_bot_of_le hn h.powerSeries_four_eq_bot

end PowerSeriesVanishing

/-! ### 3. Adashev–Kaygorodov anti-Zinbiel algebras -/

section AntiZinbiel

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear product `M : A →ₗ[R] A →ₗ[R] A` is *anti-Zinbiel* if
`M x (M y z) = -M (M x y) z + M x (M z y)` for all `x, y, z : A`. -/
def IsAntiZinbielMul (M : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ x y z : A, M x (M y z) = -M (M x y) z + M x (M z y)

/-- Definitional unfolding of `PaperLib.LinearMap.IsAntiZinbielMul`. -/
theorem isAntiZinbielMul_def (M : A →ₗ[R] A →ₗ[R] A) :
    IsAntiZinbielMul M = (∀ x y z : A, M x (M y z) = -M (M x y) z + M x (M z y)) := by rfl

/-- Characterization of `PaperLib.LinearMap.IsAntiZinbielMul`. -/
@[grind =]
theorem isAntiZinbielMul_iff {M : A →ₗ[R] A →ₗ[R] A} :
    IsAntiZinbielMul M ↔ ∀ x y z : A, M x (M y z) = -M (M x y) z + M x (M z y) := by rfl

/-- Equivalent left-associated identity `M (M x y) z = M x (M z y) - M x (M y z)` for an
anti-Zinbiel product. -/
theorem IsAntiZinbielMul.mul_mul_assoc_eq {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiZinbielMul M) (x y z : A) :
    M (M x y) z = M x (M z y) - M x (M y z) := by
  have h1 := h x y z
  exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [h1]; abel))

/-- Every anti-Zinbiel product is anti-right-commutative: `M (M x y) z = -M (M x z) y`. -/
theorem IsAntiZinbielMul.right_antiComm {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiZinbielMul M) (x y z : A) :
    M (M x y) z = -M (M x z) y := by
  rw [h.mul_mul_assoc_eq x y z, h.mul_mul_assoc_eq x z y, neg_sub]

/-- Adashev–Kaygorodov commutator theorem: the commutator bracket `LinearMap.commBracket M` of
any anti-Zinbiel multiplication `M` is anti-commutative and anti-associative. -/
theorem IsAntiZinbielMul.isAntiCommAntiAssoc_commBracket {M : A →ₗ[R] A →ₗ[R] A}
    (h : IsAntiZinbielMul M) : IsAntiCommAntiAssoc (LinearMap.commBracket M) := by
  refine ⟨LinearMap.commBracket_swap M, fun x y z ↦ ?_⟩
  simp only [LinearMap.commBracket_apply, map_sub, LinearMap.sub_apply]
  have h1 := h.mul_mul_assoc_eq x y z
  have h2 := h.mul_mul_assoc_eq z x y
  have h3 := h.right_antiComm y x z
  have h4 := h.right_antiComm z x y
  apply eq_of_sub_eq_zero
  calc
    _ = (M (M x y) z - (M x (M z y) - M x (M y z))) - (M (M y x) z + M (M y z) x) +
        ((M z (M y x) - M z (M x y)) - M (M z x) y) + (M (M z x) y + M (M z y) x) := by abel
    _ = 0 := by
      rw [h1, h3, ← h2, h4]
      abel

/-- Any bilinear derivation of `M` is also a bilinear derivation of `LinearMap.commBracket M`. -/
theorem IsBilDeriv.commBracket {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) : IsBilDeriv (LinearMap.commBracket M) D := by
  rw [isBilDeriv_iff]
  intro x y
  simp only [LinearMap.commBracket_apply, map_sub, hD.map_mul]
  abel

end AntiZinbiel

/-! ### 4. Explicit 7-dimensional model, free algebra `FreeACAAlg`, and uniqueness -/

section ModelAndFree

section ExplicitModel

variable (R : Type*) [CommRing R]

/-- Explicit 7-dimensional anti-commutative anti-associative multiplication on `Fin 7 → R`
generated by `0, 1, 2`. -/
def freeACA3Mul : (Fin 7 → R) →ₗ[R] (Fin 7 → R) →ₗ[R] (Fin 7 → R) :=
  LinearMap.mk₂ R
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => x 0 * y 1 - x 1 * y 0
      | 4 => x 2 * y 0 - x 0 * y 2
      | 5 => x 1 * y 2 - x 2 * y 1
      | 6 => x 2 * y 3 - x 3 * y 2 + x 1 * y 4 - x 4 * y 1 + x 0 * y 5 - x 5 * y 0)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- Definitional unfolding of `PaperLib.LinearMap.freeACA3Mul`. -/
theorem freeACA3Mul_def :
    freeACA3Mul R = LinearMap.mk₂ R
      (fun x y i ↦ match i with
        | 0 => 0
        | 1 => 0
        | 2 => 0
        | 3 => x 0 * y 1 - x 1 * y 0
        | 4 => x 2 * y 0 - x 0 * y 2
        | 5 => x 1 * y 2 - x 2 * y 1
        | 6 => x 2 * y 3 - x 3 * y 2 + x 1 * y 4 - x 4 * y 1 + x 0 * y 5 - x 5 * y 0)
      (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring) := by rfl

/-- Coordinate formula for `PaperLib.LinearMap.freeACA3Mul`. -/
@[simp, grind =]
theorem freeACA3Mul_apply (x y : Fin 7 → R) (i : Fin 7) :
    freeACA3Mul R x y i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => x 0 * y 1 - x 1 * y 0
      | 4 => x 2 * y 0 - x 0 * y 2
      | 5 => x 1 * y 2 - x 2 * y 1
      | 6 => x 2 * y 3 - x 3 * y 2 + x 1 * y 4 - x 4 * y 1 + x 0 * y 5 - x 5 * y 0 := by rfl

/-- `freeACA3Mul R` is anti-commutative and anti-associative over every commutative ring `R`. -/
theorem isAntiCommAntiAssoc_freeACA3Mul : IsAntiCommAntiAssoc (freeACA3Mul R) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp; ring

/-- Degree grading linear endomorphism on `Fin 7 → R` with weights `(1, 1, 1, 2, 2, 2, 3)`. -/
def freeACA3GradingDeriv : (Fin 7 → R) →ₗ[R] (Fin 7 → R) where
  toFun x i := match i with
    | 0 => x 0
    | 1 => x 1
    | 2 => x 2
    | 3 => 2 * x 3
    | 4 => 2 * x 4
    | 5 => 2 * x 5
    | 6 => 3 * x 6
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `PaperLib.LinearMap.freeACA3GradingDeriv`. -/
theorem freeACA3GradingDeriv_def (x : Fin 7 → R) :
    freeACA3GradingDeriv R x = fun i ↦ match i with
      | 0 => x 0
      | 1 => x 1
      | 2 => x 2
      | 3 => 2 * x 3
      | 4 => 2 * x 4
      | 5 => 2 * x 5
      | 6 => 3 * x 6 := by rfl

/-- Coordinate evaluation of `PaperLib.LinearMap.freeACA3GradingDeriv`. -/
@[simp, grind =]
theorem freeACA3GradingDeriv_apply (x : Fin 7 → R) (i : Fin 7) :
    freeACA3GradingDeriv R x i = match i with
      | 0 => x 0
      | 1 => x 1
      | 2 => x 2
      | 3 => 2 * x 3
      | 4 => 2 * x 4
      | 5 => 2 * x 5
      | 6 => 3 * x 6 := by rfl

/-- `freeACA3GradingDeriv R` is a bilinear derivation of `freeACA3Mul R`. -/
theorem isBilDeriv_freeACA3Mul_gradingDeriv :
    IsBilDeriv (freeACA3Mul R) (freeACA3GradingDeriv R) := by
  rw [isBilDeriv_iff]
  intro x y
  ext i
  fin_cases i <;> simp <;> ring

/-- Over any nontrivial commutative ring `R`, `powerSeries (freeACA3Mul R) 3 ≠ ⊥`. -/
theorem powerSeries_freeACA3Mul_three_ne_bot [Nontrivial R] :
    powerSeries (freeACA3Mul R) 3 ≠ ⊥ := by
  intro hbot
  let e₀ : Fin 7 → R := Pi.single 0 1
  let e₁ : Fin 7 → R := Pi.single 1 1
  let e₂ : Fin 7 → R := Pi.single 2 1
  have hmem : freeACA3Mul R (freeACA3Mul R e₀ e₁) e₂ ∈ powerSeries (freeACA3Mul R) 3 := by
    rw [(isAntiCommAntiAssoc_freeACA3Mul R).powerSeries_three_eq_span_triple]
    exact Submodule.subset_span ⟨e₀, e₁, e₂, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h6 : freeACA3Mul R (freeACA3Mul R e₀ e₁) e₂ 6 = 0 := congrFun hmem 6
  simp [e₀, e₁, e₂] at h6

end ExplicitModel

section FreeACA

/-- Two-sided non-associative ideal of `FreeNonUnitalNonAssocAlgebra R ι` generated by
anti-commutativity `p * q + q * p` and anti-associativity `(p * q) * r + p * (q * r)`. -/
noncomputable def acaIdeal (R : Type*) [CommRing R] (ι : Type*) :
    Submodule R (FreeNonUnitalNonAssocAlgebra R ι) :=
  sInf {I : Submodule R (FreeNonUnitalNonAssocAlgebra R ι) |
    (∀ p q, p * q + q * p ∈ I) ∧
    (∀ p q r, (p * q) * r + p * (q * r) ∈ I) ∧
    IsBilIdeal (LinearMap.mul R (FreeNonUnitalNonAssocAlgebra R ι)) I}

/-- Definitional unfolding of `PaperLib.LinearMap.acaIdeal`. -/
theorem acaIdeal_def (R : Type*) [CommRing R] (ι : Type*) :
    acaIdeal R ι = sInf {I : Submodule R (FreeNonUnitalNonAssocAlgebra R ι) |
      (∀ p q, p * q + q * p ∈ I) ∧
      (∀ p q r, (p * q) * r + p * (q * r) ∈ I) ∧
      IsBilIdeal (LinearMap.mul R (FreeNonUnitalNonAssocAlgebra R ι)) I} := by rfl

/-- `acaIdeal R ι` is a two-sided bilinear ideal for multiplication on
`FreeNonUnitalNonAssocAlgebra R ι`. -/
theorem acaIdeal_isBilIdeal (R : Type*) [CommRing R] (ι : Type*) :
    IsBilIdeal (LinearMap.mul R (FreeNonUnitalNonAssocAlgebra R ι)) (acaIdeal R ι) := by
  rw [isBilIdeal_iff]
  intro x y hy
  simp only [acaIdeal_def, Submodule.mem_sInf] at hy ⊢
  exact ⟨fun I hI ↦ hI.2.2.mul_mem_left x (hy I hI),
    fun I hI ↦ hI.2.2.mul_mem_right x (hy I hI)⟩

/-- Anti-commutativity elements `p * q + q * p` lie in `acaIdeal R ι`. -/
theorem add_swap_mem_acaIdeal (R : Type*) [CommRing R] {ι : Type*}
    (p q : FreeNonUnitalNonAssocAlgebra R ι) : p * q + q * p ∈ acaIdeal R ι := by
  rw [acaIdeal_def, Submodule.mem_sInf]
  exact fun _ hI ↦ hI.1 p q

/-- Anti-associativity elements `(p * q) * r + p * (q * r)` lie in `acaIdeal R ι`. -/
theorem antiAssoc_mem_acaIdeal (R : Type*) [CommRing R] {ι : Type*}
    (p q r : FreeNonUnitalNonAssocAlgebra R ι) : (p * q) * r + p * (q * r) ∈ acaIdeal R ι := by
  rw [acaIdeal_def, Submodule.mem_sInf]
  exact fun _ hI ↦ hI.2.1 p q r

/-- `acaIdeal R ι` is contained in any two-sided bilinear ideal containing all anti-commutativity
and anti-associativity relators. -/
theorem acaIdeal_le (R : Type*) [CommRing R] (ι : Type*)
    (I : Submodule R (FreeNonUnitalNonAssocAlgebra R ι))
    (hac : ∀ p q, p * q + q * p ∈ I)
    (haa : ∀ p q r, (p * q) * r + p * (q * r) ∈ I)
    (hI : IsBilIdeal (LinearMap.mul R (FreeNonUnitalNonAssocAlgebra R ι)) I) :
    acaIdeal R ι ≤ I := by
  rw [acaIdeal_def]
  exact sInf_le ⟨hac, haa, hI⟩

/-- The universal free anti-commutative anti-associative `R`-algebra on generators `ι`. -/
abbrev FreeACAAlg (R : Type*) [CommRing R] (ι : Type*) :=
  FreeNonUnitalNonAssocAlgebra R ι ⧸ acaIdeal R ι

namespace FreeACAAlg

/-- Quotient bilinear multiplication on `FreeACAAlg R ι`. -/
noncomputable def mul (R : Type*) [CommRing R] (ι : Type*) :
    FreeACAAlg R ι →ₗ[R] FreeACAAlg R ι →ₗ[R] FreeACAAlg R ι :=
  quotientBil (LinearMap.mul R (FreeNonUnitalNonAssocAlgebra R ι)) (acaIdeal_isBilIdeal R ι)

/-- Definitional unfolding of `PaperLib.LinearMap.FreeACAAlg.mul`. -/
theorem mul_def (R : Type*) [CommRing R] (ι : Type*) :
    mul R ι = quotientBil (LinearMap.mul R (FreeNonUnitalNonAssocAlgebra R ι))
      (acaIdeal_isBilIdeal R ι) := by rfl

/-- Evaluation of `PaperLib.LinearMap.FreeACAAlg.mul` on `Submodule.Quotient.mk` cosets. -/
@[simp, grind =]
theorem mul_mk (R : Type*) [CommRing R] (ι : Type*)
    (p q : FreeNonUnitalNonAssocAlgebra R ι) :
    mul R ι (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (p * q) := by
  rw [mul_def, quotientBil_mk]
  rfl

/-- Canonical image of generator `i : ι` in `FreeACAAlg R ι`. -/
noncomputable def of (R : Type*) [CommRing R] {ι : Type*} (i : ι) : FreeACAAlg R ι :=
  Submodule.Quotient.mk (FreeNonUnitalNonAssocAlgebra.of R i)

/-- Definitional unfolding of `PaperLib.LinearMap.FreeACAAlg.of`. -/
theorem of_def (R : Type*) [CommRing R] {ι : Type*} (i : ι) :
    of R i = Submodule.Quotient.mk (FreeNonUnitalNonAssocAlgebra.of R i) := by rfl

end FreeACAAlg

/-- `FreeACAAlg.mul R ι` is anti-commutative and anti-associative. -/
theorem isAntiCommAntiAssoc_freeACAAlg (R : Type*) [CommRing R] (ι : Type*) :
    IsAntiCommAntiAssoc (FreeACAAlg.mul R ι) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply eq_neg_of_add_eq_zero_left
    rw [FreeACAAlg.mul_mk, FreeACAAlg.mul_mk, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero]
    exact add_swap_mem_acaIdeal R p q
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    apply eq_neg_of_add_eq_zero_left
    rw [FreeACAAlg.mul_mk, FreeACAAlg.mul_mk, FreeACAAlg.mul_mk, FreeACAAlg.mul_mk,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact antiAssoc_mem_acaIdeal R p q r

namespace FreeACAAlg

/-- Universal `R`-linear lift `FreeACAAlg R ι →ₗ[R] A` determined by `f : ι → A` into any
anti-commutative anti-associative product `M : A →ₗ[R] A →ₗ[R] A`. -/
noncomputable def lift {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {M : A →ₗ[R] A →ₗ[R] A} (hM : IsAntiCommAntiAssoc M) (f : ι → A) :
    FreeACAAlg R ι →ₗ[R] A :=
  let φ : FreeNonUnitalNonAssocAlgebra R ι →ₙₐ[R] LinearMap.BilinAlg M :=
    FreeNonUnitalNonAssocAlgebra.lift R (fun i ↦ LinearMap.toBilinAlg M (f i))
  let φlin : FreeNonUnitalNonAssocAlgebra R ι →ₗ[R] A :=
    { toFun := fun p ↦ LinearMap.ofBilinAlg M (φ p)
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp }
  (acaIdeal R ι).liftQ φlin (acaIdeal_le R ι (LinearMap.ker φlin)
    (fun p q ↦ by
      rw [LinearMap.mem_ker]
      change LinearMap.ofBilinAlg M (φ (p * q + q * p)) = 0
      rw [map_add, map_mul, map_mul, map_add, LinearMap.ofBilinAlg_mul,
        LinearMap.ofBilinAlg_mul, hM.antiComm, neg_add_cancel])
    (fun p q r ↦ by
      rw [LinearMap.mem_ker]
      change LinearMap.ofBilinAlg M (φ ((p * q) * r + p * (q * r))) = 0
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_add,
        LinearMap.ofBilinAlg_mul, LinearMap.ofBilinAlg_mul, LinearMap.ofBilinAlg_mul,
        LinearMap.ofBilinAlg_mul, hM.antiAssoc, neg_add_cancel])
    (isBilIdeal_iff.mpr fun x y hy ↦ by
      rw [LinearMap.mem_ker] at hy ⊢
      refine ⟨?_, ?_⟩
      · change LinearMap.ofBilinAlg M (φ (x * y)) = 0
        rw [map_mul, LinearMap.ofBilinAlg_mul]
        exact show M (φlin x) (φlin y) = 0 by rw [hy, map_zero]
      · change LinearMap.ofBilinAlg M (φ (y * x)) = 0
        rw [map_mul, LinearMap.ofBilinAlg_mul]
        exact show M (φlin y) (φlin x) = 0 by rw [hy, map_zero, LinearMap.zero_apply]))

/-- Definitional `liftQ` unfolding of `PaperLib.LinearMap.FreeACAAlg.lift` on cosets. -/
theorem lift_mk {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {M : A →ₗ[R] A →ₗ[R] A} (hM : IsAntiCommAntiAssoc M) (f : ι → A)
    (p : FreeNonUnitalNonAssocAlgebra R ι) :
    lift hM f (Submodule.Quotient.mk p) =
      LinearMap.ofBilinAlg M
        (FreeNonUnitalNonAssocAlgebra.lift R (fun i ↦ LinearMap.toBilinAlg M (f i)) p) := by rfl

/-- `FreeACAAlg.lift hM f` evaluates to `f i` on the canonical generator `FreeACAAlg.of R i`. -/
@[simp, grind =]
theorem lift_of {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {M : A →ₗ[R] A →ₗ[R] A} (hM : IsAntiCommAntiAssoc M) (f : ι → A) (i : ι) :
    lift hM f (of R i) = f i := by
  rw [of_def, lift_mk, FreeNonUnitalNonAssocAlgebra.lift_of_apply, LinearMap.ofBilinAlg_toBilinAlg]

/-- `FreeACAAlg.lift hM f` intertwines `FreeACAAlg.mul R ι` and `M`. -/
@[simp, grind =]
theorem lift_mul {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {M : A →ₗ[R] A →ₗ[R] A} (hM : IsAntiCommAntiAssoc M) (f : ι → A)
    (x y : FreeACAAlg R ι) :
    lift hM f (mul R ι x y) = M (lift hM f x) (lift hM f y) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [mul_mk, lift_mk, map_mul, LinearMap.ofBilinAlg_mul, lift_mk, lift_mk]

/-- Uniqueness principle: two `R`-linear maps `FreeACAAlg R ι →ₗ[R] A` that intertwine
`FreeACAAlg.mul R ι` with `M` and agree on `FreeACAAlg.of R i` are equal. -/
theorem hom_ext {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {M : A →ₗ[R] A →ₗ[R] A} {g₁ g₂ : FreeACAAlg R ι →ₗ[R] A}
    (hmul₁ : ∀ x y, g₁ (mul R ι x y) = M (g₁ x) (g₁ y))
    (hmul₂ : ∀ x y, g₂ (mul R ι x y) = M (g₂ x) (g₂ y))
    (hof : ∀ i : ι, g₁ (of R i) = g₂ (of R i)) : g₁ = g₂ := by
  let G₁ : FreeNonUnitalNonAssocAlgebra R ι →ₙₐ[R] LinearMap.BilinAlg M :=
    { toFun := fun p ↦ LinearMap.toBilinAlg M (g₁ (Submodule.Quotient.mk p))
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [Submodule.Quotient.mk_add]
      map_mul' := fun p q ↦ by simp [← mul_mk, hmul₁, LinearMap.toBilinAlg_mul]
      map_smul' := fun r p ↦ by simp [Submodule.Quotient.mk_smul] }
  let G₂ : FreeNonUnitalNonAssocAlgebra R ι →ₙₐ[R] LinearMap.BilinAlg M :=
    { toFun := fun p ↦ LinearMap.toBilinAlg M (g₂ (Submodule.Quotient.mk p))
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [Submodule.Quotient.mk_add]
      map_mul' := fun p q ↦ by simp [← mul_mk, hmul₂, LinearMap.toBilinAlg_mul]
      map_smul' := fun r p ↦ by simp [Submodule.Quotient.mk_smul] }
  have hG : G₁ = G₂ := FreeNonUnitalNonAssocAlgebra.hom_ext R fun i ↦ by
    change LinearMap.toBilinAlg M (g₁ (of R i)) = LinearMap.toBilinAlg M (g₂ (of R i))
    rw [hof i]
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (LinearMap.toBilinAlg M).injective (DFunLike.congr_fun hG p)

end FreeACAAlg

end FreeACA

section ThreeEquiv

private lemma modelMap_mul {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup A] [Module R A] {M : A →ₗ[R] A →ₗ[R] A} (hM : IsAntiCommAntiAssoc M)
    (a b c : A) (x y : Fin 7 → R) :
    let u : Fin 7 → A
      | 0 => a | 1 => b | 2 => c | 3 => M a b | 4 => M c a | 5 => M b c | 6 => M c (M a b)
    (∑ k : Fin 7, freeACA3Mul R x y k • u k) =
      M (∑ k : Fin 7, x k • u k) (∑ k : Fin 7, y k • u k) := by
  intro u
  have hu10 : M (u 1) (u 0) = -u 3 := hM.antiComm b a
  have hu02 : M (u 0) (u 2) = -u 4 := hM.antiComm a c
  have hu21 : M (u 2) (u 1) = -u 5 := hM.antiComm c b
  have hu14 : M (u 1) (u 4) = u 6 := by
    change M b (M c a) = M c (M a b)
    rw [hM.antiComm b (M c a), hM.antiAssoc c a b, neg_neg]
  have hu05 : M (u 0) (u 5) = u 6 := by
    change M a (M b c) = M c (M a b)
    rw [← neg_neg (M a (M b c)), ← hM.antiAssoc a b c, hM.antiComm (M a b) c, neg_neg]
  have hu32 : M (u 3) (u 2) = -u 6 := hM.antiComm (M a b) c
  have hu41 : M (u 4) (u 1) = -u 6 := by rw [hM.antiComm, hu14]
  have hu50 : M (u 5) (u 0) = -u 6 := by rw [hM.antiComm, hu05]
  have hu6_eq : u 6 = -M (M c a) b := by
    change M c (M a b) = -M (M c a) b
    rw [hM.antiAssoc c a b, neg_neg]
  have h6L : ∀ w, M (u 6) w = 0 := fun w ↦ by
    rw [hu6_eq, map_neg, LinearMap.neg_apply, hM.quad_eq_zero, neg_zero]
  have h6R : ∀ w, M w (u 6) = 0 := fun w ↦ by
    rw [hu6_eq, map_neg, hM.mul_triple_eq_zero, neg_zero]
  have hu03 : M (u 0) (u 3) = 0 := (mul_left_mul_eq_zero hM a b).1
  have hu13 : M (u 1) (u 3) = 0 := (mul_left_mul_eq_zero hM a b).2
  have hu24 : M (u 2) (u 4) = 0 := (mul_left_mul_eq_zero hM c a).1
  have hu04 : M (u 0) (u 4) = 0 := (mul_left_mul_eq_zero hM c a).2
  have hu15 : M (u 1) (u 5) = 0 := (mul_left_mul_eq_zero hM b c).1
  have hu25 : M (u 2) (u 5) = 0 := (mul_left_mul_eq_zero hM b c).2
  have hu30 : M (u 3) (u 0) = 0 := hM.triple_eq_zero_of_eq_left_right rfl b
  have hu31 : M (u 3) (u 1) = 0 := hM.triple_eq_zero_of_eq_mid_right rfl a
  have hu42 : M (u 4) (u 2) = 0 := hM.triple_eq_zero_of_eq_left_right rfl a
  have hu40 : M (u 4) (u 0) = 0 := hM.triple_eq_zero_of_eq_mid_right rfl c
  have hu51 : M (u 5) (u 1) = 0 := hM.triple_eq_zero_of_eq_left_right rfl c
  have hu52 : M (u 5) (u 2) = 0 := hM.triple_eq_zero_of_eq_mid_right rfl b
  let x₁ := x 0 • u 0 + x 1 • u 1 + x 2 • u 2
  let x₂ := x 3 • u 3 + x 4 • u 4 + x 5 • u 5
  let y₁ := y 0 • u 0 + y 1 • u 1 + y 2 • u 2
  let y₂ := y 3 • u 3 + y 4 • u 4 + y 5 • u 5
  have hx : ∑ k : Fin 7, x k • u k = x₁ + x₂ + x 6 • u 6 := by
    simp only [Fin.sum_univ_seven, x₁, x₂]; abel
  have hy : ∑ k : Fin 7, y k • u k = y₁ + y₂ + y 6 • u 6 := by
    simp only [Fin.sum_univ_seven, y₁, y₂]; abel
  have hxy2 : M x₂ y₂ = 0 := by
    simp only [x₂, y₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    change y 3 • (x 3 • M (M a b) (M a b) + x 4 • M (M c a) (M a b) + x 5 • M (M b c) (M a b)) +
      y 4 • (x 3 • M (M a b) (M c a) + x 4 • M (M c a) (M c a) + x 5 • M (M b c) (M c a)) +
      y 5 • (x 3 • M (M a b) (M b c) + x 4 • M (M c a) (M b c) + x 5 • M (M b c) (M b c)) = 0
    simp only [hM.double_eq_zero, smul_zero, add_zero]
  have hL : ∑ k : Fin 7, freeACA3Mul R x y k • u k =
      (x 0 * y 1 - x 1 * y 0) • u 3 + (x 2 * y 0 - x 0 * y 2) • u 4 +
        (x 1 * y 2 - x 2 * y 1) • u 5 +
        (x 2 * y 3 - x 3 * y 2 + x 1 * y 4 - x 4 * y 1 + x 0 * y 5 - x 5 * y 0) • u 6 := by
    simp only [Fin.sum_univ_seven, freeACA3Mul_apply, zero_smul, zero_add]
  have hxy1 : M x₁ y₁ =
      (x 0 * y 1 - x 1 * y 0) • u 3 + (x 2 * y 0 - x 0 * y 2) • u 4 +
        (x 1 * y 2 - x 2 * y 1) • u 5 := by
    simp only [x₁, y₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hM.self_mul_self, hu10, hu02, hu21]
    change y 0 • (x 0 • 0 + x 1 • (-u 3) + x 2 • u 4) +
      y 1 • (x 0 • u 3 + x 1 • 0 + x 2 • (-u 5)) +
      y 2 • (x 0 • (-u 4) + x 1 • u 5 + x 2 • 0) = _
    module
  have hxy12 : M x₁ y₂ = (x 0 * y 5 + x 1 * y 4 + x 2 * y 3) • u 6 := by
    simp only [x₁, y₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hu03, hu13, hu24, hu04, hu15, hu25, hu14, hu05]
    change y 3 • (x 0 • 0 + x 1 • 0 + x 2 • u 6) +
      y 4 • (x 0 • 0 + x 1 • u 6 + x 2 • 0) +
      y 5 • (x 0 • u 6 + x 1 • 0 + x 2 • 0) = _
    module
  have hxy21 : M x₂ y₁ = -(x 3 * y 2 + x 4 * y 1 + x 5 * y 0) • u 6 := by
    simp only [x₂, y₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hu30, hu31, hu42, hu40, hu51, hu52, hu32, hu41, hu50]
    module
  rw [hL, hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h6L, h6R,
    smul_zero, add_zero, hxy2, hxy1, hxy12, hxy21]
  module

namespace FreeACAAlg

/-- Over any commutative ring `R` with `2` invertible, the free anti-commutative
anti-associative algebra on 3 generators is linearly equivalent to the 7-dimensional model
`Fin 7 → R`. -/
noncomputable def threeEquivModel (R : Type*) [CommRing R] [Invertible (2 : R)] :
    FreeACAAlg R (Fin 3) ≃ₗ[R] (Fin 7 → R) :=
  let φ : FreeACAAlg R (Fin 3) →ₗ[R] (Fin 7 → R) :=
    lift (isAntiCommAntiAssoc_freeACA3Mul R) (fun i ↦ Pi.single (Fin.castAdd 4 i) 1)
  let u : Fin 7 → FreeACAAlg R (Fin 3)
    | 0 => of R 0
    | 1 => of R 1
    | 2 => of R 2
    | 3 => mul R (Fin 3) (of R 0) (of R 1)
    | 4 => mul R (Fin 3) (of R 2) (of R 0)
    | 5 => mul R (Fin 3) (of R 1) (of R 2)
    | 6 => mul R (Fin 3) (of R 2) (mul R (Fin 3) (of R 0) (of R 1))
  let ψ : (Fin 7 → R) →ₗ[R] FreeACAAlg R (Fin 3) :=
    { toFun := fun c ↦ ∑ k : Fin 7, c k • u k
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hφu : ∀ k : Fin 7, φ (u k) = Pi.single k 1 := by
    intro k
    fin_cases k
    · simp only [φ, u, lift_of]; rfl
    · simp only [φ, u, lift_of]; rfl
    · simp only [φ, u, lift_of]; rfl
    · simp only [φ, u, lift_mul, lift_of]
      ext j; fin_cases j <;> simp
    · simp only [φ, u, lift_mul, lift_of]
      ext j; fin_cases j <;> simp
    · simp only [φ, u, lift_mul, lift_of]
      ext j; fin_cases j <;> simp
    · simp only [φ, u, lift_mul, lift_of]
      ext j; fin_cases j <;> simp
  have hφψ : φ.comp ψ = LinearMap.id := by
    ext c i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, hφu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hψφ : ψ.comp φ = LinearMap.id := by
    refine hom_ext (M := mul R (Fin 3))
      (fun x y ↦ by
        simp only [LinearMap.comp_apply, φ, lift_mul]
        exact modelMap_mul (isAntiCommAntiAssoc_freeACAAlg R (Fin 3)) (of R 0) (of R 1) (of R 2)
          (φ x) (φ y))
      (fun x y ↦ by simp)
      (fun i ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, φ, lift_of, ψ, LinearMap.coe_mk,
          AddHom.coe_mk]
        fin_cases i <;> simp [u])
  LinearEquiv.ofLinearMap φ ψ hφψ hψφ

/-- `FreeACAAlg.threeEquivModel R` maps each canonical generator `FreeACAAlg.of R i` to the
standard basis vector `Pi.single (Fin.castAdd 4 i) 1`. -/
@[simp, grind =]
theorem threeEquivModel_of (R : Type*) [CommRing R] [Invertible (2 : R)] (i : Fin 3) :
    threeEquivModel R (of R i) = Pi.single (Fin.castAdd 4 i) 1 := by
  change lift (isAntiCommAntiAssoc_freeACA3Mul R) (fun j ↦ Pi.single (Fin.castAdd 4 j) 1)
    (of R i) = _
  rw [lift_of]

/-- `FreeACAAlg.threeEquivModel R` intertwines `FreeACAAlg.mul R (Fin 3)` and
`freeACA3Mul R`. -/
@[simp, grind =]
theorem threeEquivModel_mul (R : Type*) [CommRing R] [Invertible (2 : R)]
    (x y : FreeACAAlg R (Fin 3)) :
    threeEquivModel R (mul R (Fin 3) x y) =
      freeACA3Mul R (threeEquivModel R x) (threeEquivModel R y) := by
  change (lift (isAntiCommAntiAssoc_freeACA3Mul R) (fun i ↦ Pi.single (Fin.castAdd 4 i) 1))
    (mul R (Fin 3) x y) = _
  rw [lift_mul]
  rfl

/-- Inverse intertwining of `FreeACAAlg.threeEquivModel R` between `freeACA3Mul R` and
`FreeACAAlg.mul R (Fin 3)`. -/
theorem threeEquivModel_symm_mul (R : Type*) [CommRing R] [Invertible (2 : R)]
    (x y : Fin 7 → R) :
    (threeEquivModel R).symm (freeACA3Mul R x y) =
      mul R (Fin 3) ((threeEquivModel R).symm x) ((threeEquivModel R).symm y) :=
  (threeEquivModel R).injective (by simp)

/-- Over any field `K` with `2 ≠ 0`, the free anti-commutative anti-associative algebra on 3
generators has dimension `7`. -/
theorem finrank_fin_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (FreeACAAlg K (Fin 3)) = 7 := by
  let hinv : Invertible (2 : K) := invertibleOfNonzero h2
  rw [(threeEquivModel K).finrank_eq, Module.finrank_fin_fun]

end FreeACAAlg

end ThreeEquiv

section Uniqueness

/-- **Dimension-7 uniqueness**: any 7-dimensional anti-commutative anti-associative algebra over a
field `K` with `2 ≠ 0` and `powerSeries M 3 ≠ ⊥` is isomorphic to `FreeACAAlg K (Fin 3)`. -/
theorem IsAntiCommAntiAssoc.exists_linearEquiv_freeACAAlg_fin_three
    {K A : Type*} [Field K] (h2 : (2 : K) ≠ 0) [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {M : A →ₗ[K] A →ₗ[K] A} (hM : IsAntiCommAntiAssoc M)
    (hdim : Module.finrank K A = 7) (h3 : powerSeries M 3 ≠ ⊥) :
    ∃ e : FreeACAAlg K (Fin 3) ≃ₗ[K] A,
      ∀ x y, e (FreeACAAlg.mul K (Fin 3) x y) = M (e x) (e y) := by
  let hinv : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨x, y, z, hxyz⟩ : ∃ x y z : A, M (M x y) z ≠ 0 := by
    by_contra! hall
    apply h3
    rw [hM.powerSeries_three_eq_span_triple, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨a, b, c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact hall a b c
  let v : Fin 7 → A
    | 0 => x | 1 => y | 2 => z | 3 => M x y | 4 => M z x | 5 => M y z | 6 => M (M x y) z
  have hv_indep : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hsum' : c 0 • x + c 1 • y + c 2 • z + c 3 • M x y + c 4 • M z x +
        c 5 • M y z + c 6 • M (M x y) z = 0 := by
      simpa [v, Fin.sum_univ_seven, add_assoc] using hsum
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun u ↦ M (M u y) z) hsum'
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, hM.triple_self_left, hM.triple_eq_zero_of_eq_left_right rfl,
        hM.quad_eq_zero, smul_zero, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hxyz
    have hc1 : c 1 = 0 := by
      have h1 := congrArg (fun u ↦ M (M x u) z) hsum'
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, hM.triple_self_left, hM.triple_eq_zero_of_eq_mid_right rfl,
        mul_mul_mul_right_eq_zero hM, smul_zero, add_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_right hxyz
    have hc2 : c 2 = 0 := by
      have h2' := congrArg (fun u ↦ M (M x y) u) hsum'
      simp only [map_add, map_smul, map_zero,
        hM.triple_eq_zero_of_eq_left_right rfl, hM.triple_eq_zero_of_eq_mid_right rfl,
        hM.double_eq_zero, smul_zero, add_zero, zero_add] at h2'
      exact (smul_eq_zero.mp h2').resolve_right hxyz
    have hsum3 : c 3 • M x y + c 4 • M z x + c 5 • M y z + c 6 • M (M x y) z = 0 := by
      simpa [hc0, hc1, hc2] using hsum'
    have hc3 : c 3 = 0 := by
      have h3' := congrArg (fun u ↦ M u z) hsum3
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, hM.triple_eq_zero_of_eq_left_right rfl,
        hM.triple_eq_zero_of_eq_mid_right rfl, smul_zero, add_zero] at h3'
      exact (smul_eq_zero.mp h3').resolve_right hxyz
    have hc4 : c 4 = 0 := by
      have h4' := congrArg (fun u ↦ M u y) hsum3
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, hM.triple_eq_zero_of_eq_mid_right rfl,
        hM.triple_eq_zero_of_eq_left_right rfl, hM.triple_cycle z x y,
        hM.quad_eq_zero, smul_zero, add_zero, zero_add] at h4'
      exact (smul_eq_zero.mp h4').resolve_right hxyz
    have hc5 : c 5 = 0 := by
      have h5' := congrArg (fun u ↦ M u x) hsum3
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, hM.triple_eq_zero_of_eq_left_right rfl,
        hM.triple_eq_zero_of_eq_mid_right rfl, ← hM.triple_cycle x y z,
        hM.quad_eq_zero, smul_zero, add_zero, zero_add] at h5'
      exact (smul_eq_zero.mp h5').resolve_right hxyz
    have hc6 : c 6 = 0 := by
      have h6' : c 6 • M (M x y) z = 0 := by simpa [hc3, hc4, hc5] using hsum3
      exact (smul_eq_zero.mp h6').resolve_right hxyz
    intro i
    fin_cases i <;> assumption
  have hv_span : Submodule.span K (Set.range v) = ⊤ :=
    hv_indep.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim])
  let gen : Fin 3 → A | 0 => x | 1 => y | 2 => z
  let φ : FreeACAAlg K (Fin 3) →ₗ[K] A := FreeACAAlg.lift hM gen
  have hrange : ∀ k : Fin 7, v k ∈ LinearMap.range φ := by
    intro k
    fin_cases k
    · exact ⟨FreeACAAlg.of K 0, FreeACAAlg.lift_of hM gen 0⟩
    · exact ⟨FreeACAAlg.of K 1, FreeACAAlg.lift_of hM gen 1⟩
    · exact ⟨FreeACAAlg.of K 2, FreeACAAlg.lift_of hM gen 2⟩
    · exact ⟨FreeACAAlg.mul K (Fin 3) (FreeACAAlg.of K 0) (FreeACAAlg.of K 1), by
        simp [φ, v, gen]⟩
    · exact ⟨FreeACAAlg.mul K (Fin 3) (FreeACAAlg.of K 2) (FreeACAAlg.of K 0), by
        simp [φ, v, gen]⟩
    · exact ⟨FreeACAAlg.mul K (Fin 3) (FreeACAAlg.of K 1) (FreeACAAlg.of K 2), by
        simp [φ, v, gen]⟩
    · exact ⟨FreeACAAlg.mul K (Fin 3)
        (FreeACAAlg.mul K (Fin 3) (FreeACAAlg.of K 0) (FreeACAAlg.of K 1))
        (FreeACAAlg.of K 2), by simp [φ, v, gen]⟩
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hv_span, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hrange k
  have hfin : FiniteDimensional K (FreeACAAlg K (Fin 3)) :=
    Module.Finite.equiv (FreeACAAlg.threeEquivModel K).symm
  have hbij : Function.Bijective φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((FreeACAAlg.finrank_fin_three h2).trans hdim.symm)).mpr hsurj, hsurj⟩
  exact ⟨LinearEquiv.ofBijective φ hbij, fun a b ↦ FreeACAAlg.lift_mul hM gen a b⟩

end Uniqueness

end ModelAndFree

/-! ### 5. Characteristic-2 sharpness witness -/

section SharpnessWitness

/-- Over `ZMod 2`, standard multiplication `LinearMap.mul (ZMod 2) (ZMod 2)` is anti-commutative
and anti-associative. -/
theorem isAntiCommAntiAssoc_mul_zmod_two :
    IsAntiCommAntiAssoc (LinearMap.mul (ZMod 2) (ZMod 2)) := by
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  exact ⟨fun x y ↦ by simp [hneg, mul_comm], fun x y z ↦ by simp [hneg, mul_assoc]⟩

/-- Sharpness witness for Remm's nilpotency theorem: over `ZMod 2`,
`LinearMap.mul (ZMod 2) (ZMod 2)` satisfies `IsAntiCommAntiAssoc` while
`powerSeries (LinearMap.mul (ZMod 2) (ZMod 2)) 4 ≠ ⊥`. -/
theorem powerSeries_mul_zmod_two_four_ne_bot :
    powerSeries (LinearMap.mul (ZMod 2) (ZMod 2)) 4 ≠ ⊥ :=
  powerSeries_mul_ne_bot (ZMod 2) 4

end SharpnessWitness

end PaperLib.LinearMap
