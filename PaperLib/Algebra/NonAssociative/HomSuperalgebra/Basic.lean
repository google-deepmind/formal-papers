module

public import PaperLib.Algebra.NonAssociative.HomSuperalgebra.Defs
public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right

/-!
# Left and Right Hom-Leibniz Superalgebras and Hom-Lie-Yamaguti Superalgebras

Characteristic-free theory of left and right Hom-Leibniz superalgebras, their derived graded
identities, and the construction of Hom-Lie-Yamaguti superalgebras from multiplicative left
Hom-Leibniz superalgebras over an arbitrary commutative ring `R`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.toLeftLeibnizRing`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.toLeftLeibnizAlgebra`,
  `PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra.toRightLeibnizRing`,
  `PaperLib.HomSuperalgebra.IsRightHomLeibnizSuperalgebra.toRightLeibnizAlgebra`: left and right
  Hom-Leibniz superalgebras and bridges to `LeftLeibnizAlgebra` and `RightLeibnizAlgebra`.
- `PaperLib.HomSuperalgebra.IsHomTernarySkewFirstTwo`,
  `PaperLib.HomSuperalgebra.IsHomLieYamagutiSuperalgebra`,
  `PaperLib.HomSuperalgebra.yamagutiTernary`: Hom-Lie-Yamaguti superalgebras and the canonical
  Yamaguti ternary bracket.

## Main results

- `PaperLib.HomSuperalgebra.IsHomLieSuperalgebra.isLeftHomLeibnizSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.isHomLieSuperalgebra`,
  `PaperLib.HomSuperalgebra.isRightHomLeibnizSuperalgebra_flip_iff`,
  `PaperLib.HomSuperalgebra.isLeftHomLeibnizSuperalgebra_purelyEvenGrading_id_iff`,
  `PaperLib.HomSuperalgebra.isRightHomLeibnizSuperalgebra_purelyEvenGrading_id_iff`,
  `PaperLib.HomSuperalgebra.isLeftHomLeibnizSuperalgebra_of_leftLeibnizAlgebra`: opposite duality,
  Hom-Lie bridges, and purely even Leibniz reductions.
- `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.homAssociator_eq`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.mul_add_swap_mul_alpha`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.mul_swap_mul_alpha`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.mul_self_mul_alpha_of_mem_zero`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.unnormSuperComm_mul_alpha`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.alpha_mul_unnormSuperComm`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.cyclic_mul_alpha_mul_alpha_sq`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.isHomAkivisSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.koszulSign_smul_homSuperJacobianHom_eq`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.isHomLieAdmissibleSuper_iff`:
  characteristic-free derived identities of left Hom-Leibniz superalgebras.
- `PaperLib.HomSuperalgebra.isHomLieYamagutiSuperalgebra_zero_tern_iff`,
  `PaperLib.HomSuperalgebra.isHomLieYamagutiSuperalgebra_purelyEvenGrading_iff`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.yamagutiTernary_eq_homAssociator_sub`,
  `PaperLib.HomSuperalgebra.IsLeftHomLeibnizSuperalgebra.isHomLieYamagutiSuperalgebra` (and
  `yamagutiTernary_eq_neg_half_unnormSuperComm`): reductions of Hom-Lie-Yamaguti superalgebras and
  the canonical structure on every multiplicative left Hom-Leibniz superalgebra.

## References

- K. Yamaguti, *On the Lie Triple System and its Generalization*, Hiroshima Math. J. (1958),
  doi:10.32917/hmj/1555639527.
- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Mathematics **716**,
  Springer-Verlag, Berlin, 1979, doi:10.1007/bfb0070929.
- H. C. Myung, *Malcev-Admissible Algebras*, Progress in Mathematics **64**, Birkhäuser Boston,
  1986, doi:10.1007/978-1-4899-6661-2.
- J.-L. Loday and T. Pirashvili, *Universal enveloping algebras of Leibniz algebras and
  (co)homology*, Math. Ann. **296** (1993), 139–158, doi:10.1007/bf01445099.
- D. Liu and N. Hu, *Leibniz Superalgebras and Central Extensions*, J. Algebra Appl. **5** (2006),
  no. 6, 765–780, doi:10.1142/s0219498806001983.
* Donatien Gaparayi, Sylvain Attan, A. Nourou Issa, *On Hom-Leibniz and Hom-Lie-Yamaguti
  Superalgebras*, arXiv:1805.04998 (2018) (source licensed under CC BY 4.0).

## Tags

Hom-Leibniz superalgebra, Hom-Lie-Yamaguti superalgebra, Yamaguti ternary bracket
-/

public section

namespace PaperLib.HomSuperalgebra

open _root_.Superalgebra PaperLib.Superalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma koszulSign_smul_eq_zero_iff {M : Type*} [AddCommGroup M] (i j : ZMod 2) (x : M) :
    koszulSign i j • x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa only [smul_smul, koszulSign_mul_self, one_smul, smul_zero] using
      congrArg (koszulSign i j • ·) h, fun h ↦ by rw [h, smul_zero]⟩

private lemma purelyEvenGrading_isHomogeneous_alpha {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] (α : A →ₗ[R] A) :
    LinearMap.IsHomogeneous α (purelyEvenGrading R A) (purelyEvenGrading R A) 0 :=
  LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact mem_purelyEvenGrading_zero R A _
    · rw [(mem_purelyEvenGrading_one_iff R A).mp hx, map_zero]; exact zero_mem _

private lemma purelyEven_one_eq_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {x : A} (hx : x ∈ purelyEvenGrading R A 1) : x = 0 :=
  (mem_purelyEvenGrading_one_iff R A).mp hx

/-! ### 1. Left and right Hom-Leibniz superalgebras -/

section HomLeibnizDefs
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A multiplicative left Hom-Leibniz superalgebra `(A, 𝒜, mul, α)` over `R`: `IsHomSuperalgebra`
together with `mul (α x) (mul y z) = mul (mul x y) (α z) + (-1)^(|x||y|) • mul (α y) (mul x z)`. -/
@[expose] def IsLeftHomLeibnizSuperalgebra (𝒜 : ZMod 2 → Submodule R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) : Prop :=
  IsHomSuperalgebra 𝒜 mul α ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄ (z : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      mul (α x) (mul y z) = mul (mul x y) (α z) + koszulSign i j • mul (α y) (mul x z)

/-- Explicit-binder characterization of `IsLeftHomLeibnizSuperalgebra`. -/
theorem isLeftHomLeibnizSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsLeftHomLeibnizSuperalgebra 𝒜 mul α ↔ IsHomSuperalgebra 𝒜 mul α ∧
      ∀ (i j : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
        mul (α x) (mul y z) = mul (mul x y) (α z) + koszulSign i j • mul (α y) (mul x z) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 z hx hy⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 _ _ _ _ z hx hy⟩⟩

section LeftDot
variable {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsLeftHomLeibnizSuperalgebra.toIsHomSuperalgebra
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) : IsHomSuperalgebra 𝒜 mul α := h.1

theorem IsLeftHomLeibnizSuperalgebra.leibniz (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α)
    {i j : ZMod 2} {x y : A} (z : A) (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    mul (α x) (mul y z) = mul (mul x y) (α z) + koszulSign i j • mul (α y) (mul x z) := h.2 z hx hy

theorem IsLeftHomLeibnizSuperalgebra.isHomogeneous_mul
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) : IsHomogeneousBilinearMap 𝒜 0 mul :=
  h.toIsHomSuperalgebra.isHomogeneous_mul

theorem IsLeftHomLeibnizSuperalgebra.isHomogeneous_alpha
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) : LinearMap.IsHomogeneous α 𝒜 𝒜 0 :=
  h.toIsHomSuperalgebra.isHomogeneous_alpha

theorem IsLeftHomLeibnizSuperalgebra.map_mul (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α)
    (x y : A) : α (mul x y) = mul (α x) (α y) := h.toIsHomSuperalgebra.map_mul x y

theorem IsLeftHomLeibnizSuperalgebra.mul_mem (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α)
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : mul x y ∈ 𝒜 (i + j) :=
  h.toIsHomSuperalgebra.mul_mem hx hy

theorem IsLeftHomLeibnizSuperalgebra.alpha_mem (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α)
    {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) : α x ∈ 𝒜 i := h.toIsHomSuperalgebra.alpha_mem hx
end LeftDot

/-- Characterization of `IsLeftHomLeibnizSuperalgebra` testing the third factor on homogeneous
elements when `[DirectSum.Decomposition 𝒜]`. -/
theorem isLeftHomLeibnizSuperalgebra_iff_mem (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsLeftHomLeibnizSuperalgebra 𝒜 mul α ↔ IsHomSuperalgebra 𝒜 mul α ∧
      ∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        mul (α x) (mul y z) = mul (mul x y) (α z) + koszulSign i j • mul (α y) (mul x z) := by
  rw [isLeftHomLeibnizSuperalgebra_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h i j _ x y z hx hy _ ↦ h i j x y z hx hy, fun h i j x y z hx hy ↦ ?_⟩
  rw [← proj_zero_add_proj_one 𝒜 z]
  simp only [map_add, smul_add, h i j 0 x y _ hx hy (proj_mem 𝒜 0 z),
    h i j 1 x y _ hx hy (proj_mem 𝒜 1 z)]; abel

private lemma homSuperJacobianHom_eq_of_isSuperSkewBilin {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hα : LinearMap.IsHomogeneous α 𝒜 𝒜 0)
    (hskew : IsSuperSkewBilin 𝒜 mul) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    homSuperJacobianHom i j k mul α x y z =
      mul (mul x y) (α z) - mul (α x) (mul y z) + koszulSign i j • mul (α y) (mul x z) := by
  have hyz : mul y z ∈ 𝒜 (j + k) := by simpa only [add_zero] using hmul hy hz
  have hxz : mul x z ∈ 𝒜 (i + k) := by simpa only [add_zero] using hmul hx hz
  have hαx : α x ∈ 𝒜 i := by simpa only [add_zero] using hα.map_mem hx
  have hαy : α y ∈ 𝒜 j := by simpa only [add_zero] using hα.map_mem hy
  have ht2 : koszulSign i (j + k) • mul (mul y z) (α x) = -(mul (α x) (mul y z)) := by
    rw [hskew.swap hyz hαx, smul_neg, smul_smul, koszulSign_comm (j + k) i,
      koszulSign_mul_self, one_smul]
  have ht3 : koszulSign k (i + j) • mul (mul z x) (α y) = koszulSign i j • mul (α y) (mul x z) := by
    rw [hskew.swap hz hx, map_neg, LinearMap.neg_apply, map_units_smul,
      units_smul_linearMap_apply, hskew.swap hxz hαy]
    simp only [smul_neg, neg_neg, smul_smul]
    congr 1
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
  rw [homSuperJacobianHom_apply, ht2, ht3, sub_eq_add_neg]

/-- Every multiplicative Hom-Lie superalgebra on an internally `ZMod 2`-decomposed superspace is
a left Hom-Leibniz superalgebra. -/
theorem IsHomLieSuperalgebra.isLeftHomLeibnizSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsHomLieSuperalgebra 𝒜 mul α) : IsLeftHomLeibnizSuperalgebra 𝒜 mul α := by
  rw [isLeftHomLeibnizSuperalgebra_iff_mem]
  refine ⟨h.toIsHomSuperalgebra, fun i j k x y z hx hy hz ↦ ?_⟩
  have hj := h.jacobi hx hy hz
  rw [homSuperJacobianHom_eq_of_isSuperSkewBilin h.toIsHomSuperalgebra.isHomogeneous_mul
    h.toIsHomSuperalgebra.isHomogeneous_alpha h.isSuperSkewBilin hx hy hz,
    sub_add_eq_add_sub, sub_eq_zero] at hj
  exact hj.symm

/-- A left Hom-Leibniz superalgebra whose multiplication is super-skew-symmetric is a Hom-Lie
superalgebra. -/
theorem IsLeftHomLeibnizSuperalgebra.isHomLieSuperalgebra {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α)
    (hskew : IsSuperSkewBilin 𝒜 mul) : IsHomLieSuperalgebra 𝒜 mul α := by
  refine ⟨h.toIsHomSuperalgebra, hskew, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [homSuperJacobianHom_eq_of_isSuperSkewBilin h.isHomogeneous_mul h.isHomogeneous_alpha
    hskew hx hy hz, h.leibniz z hx hy]
  abel

/-- On `purelyEvenGrading R A`, `IsLeftHomLeibnizSuperalgebra` reduces to multiplicativity of `α`
and the ordinary left Hom-Leibniz identity. -/
theorem isLeftHomLeibnizSuperalgebra_purelyEvenGrading_iff (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) :
    IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R A) mul α ↔
      (∀ x y : A, α (mul x y) = mul (α x) (α y)) ∧
        ∀ x y z : A, mul (α x) (mul y z) = mul (mul x y) (α z) + mul (α y) (mul x z) := by
  rw [isLeftHomLeibnizSuperalgebra_iff, isHomSuperalgebra_iff]
  refine ⟨fun ⟨⟨_, _, hmul⟩, hleib⟩ ↦ ⟨hmul, fun x y z ↦ ?_⟩, fun ⟨hmul, hleib⟩ ↦
      ⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading mul,
        purelyEvenGrading_isHomogeneous_alpha α, hmul⟩, fun i j x y z hx hy ↦ ?_⟩⟩
  · simpa only [koszulSign_zero_left, one_smul] using
      hleib 0 0 x y z (mem_purelyEvenGrading_zero R A x) (mem_purelyEvenGrading_zero R A y)
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simpa only [koszulSign_zero_left, one_smul] using hleib x y z
    all_goals try rw [purelyEven_one_eq_zero hx]
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals simp

/-- An untwisted purely even left Hom-Leibniz superalgebra induces a `LeftLeibnizRing A`. -/
@[expose, instance_reducible]
def IsLeftHomLeibnizSuperalgebra.toLeftLeibnizRing {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R A) mul LinearMap.id) :
    LeftLeibnizRing A :=
  let hpe := (isLeftHomLeibnizSuperalgebra_purelyEvenGrading_iff mul LinearMap.id).mp h
  { __ := ‹AddCommGroup A›, bracket := fun x y ↦ mul x y,
    add_lie := fun _ _ _ ↦ by simp, lie_add := fun _ _ _ ↦ by simp,
    leibniz_lie := fun x y z ↦ by simpa only [LinearMap.id_apply] using hpe.2 x y z }

/-- An untwisted purely even left Hom-Leibniz superalgebra induces a `LeftLeibnizAlgebra R A`. -/
@[expose, instance_reducible]
def IsLeftHomLeibnizSuperalgebra.toLeftLeibnizAlgebra {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R A) mul LinearMap.id) :
    @LeftLeibnizAlgebra R A _ h.toLeftLeibnizRing :=
  @LeftLeibnizAlgebra.mk R A _ h.toLeftLeibnizRing ‹Module R A›
    (fun r x y ↦ by change mul (r • x) y = r • mul x y; simp)
    (fun r x y ↦ by change mul x (r • y) = r • mul x y; simp)

/-- At `α = LinearMap.id` on `purelyEvenGrading R A`, `IsLeftHomLeibnizSuperalgebra` holds iff
`mul` realizes a `LeftLeibnizAlgebra R A` structure on `A`. -/
theorem isLeftHomLeibnizSuperalgebra_purelyEvenGrading_id_iff (mul : A →ₗ[R] A →ₗ[R] A) :
    IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R A) mul LinearMap.id ↔
      ∃ (instR : LeftLeibnizRing A) (_ : @LeftLeibnizAlgebra R A _ instR),
        instR.toAddCommGroup = ‹AddCommGroup A› ∧
          (∀ x y : A, @Bracket.bracket A A instR.toBracket x y = mul x y) := by
  refine ⟨fun h ↦ ⟨h.toLeftLeibnizRing, h.toLeftLeibnizAlgebra, rfl, fun _ _ ↦ rfl⟩,
    fun ⟨instR, _, hadd, hbr⟩ ↦ ?_⟩
  rw [isLeftHomLeibnizSuperalgebra_purelyEvenGrading_iff]
  refine ⟨fun _ _ ↦ rfl, fun x y z ↦ ?_⟩
  have hleib := @LeftLeibnizRing.leibniz_lie A instR x y z
  cases instR; dsimp only at hadd hbr; cases hadd
  simpa only [LinearMap.id_apply, hbr] using hleib

/-- A multiplicative right Hom-Leibniz superalgebra `(A, 𝒜, mul, α)` over `R`: `IsHomSuperalgebra`
together with `mul (mul x y) (α z) = mul (α x) (mul y z) + (-1)^(|y||z|) • mul (mul x z) (α y)`. -/
@[expose] def IsRightHomLeibnizSuperalgebra (𝒜 : ZMod 2 → Submodule R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) : Prop :=
  IsHomSuperalgebra 𝒜 mul α ∧
    ∀ ⦃j k : ZMod 2⦄ (x : A) ⦃y z : A⦄, y ∈ 𝒜 j → z ∈ 𝒜 k →
      mul (mul x y) (α z) = mul (α x) (mul y z) + koszulSign j k • mul (mul x z) (α y)

/-- Explicit-binder characterization of `IsRightHomLeibnizSuperalgebra`. -/
theorem isRightHomLeibnizSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsRightHomLeibnizSuperalgebra 𝒜 mul α ↔ IsHomSuperalgebra 𝒜 mul α ∧
      ∀ (j k : ZMod 2) (x y z : A), y ∈ 𝒜 j → z ∈ 𝒜 k →
        mul (mul x y) (α z) = mul (α x) (mul y z) + koszulSign j k • mul (mul x z) (α y) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ x _ _ hy hz ↦ h2 x hy hz⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ x _ _ hy hz ↦ h2 _ _ x _ _ hy hz⟩⟩

section RightDot
variable {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsRightHomLeibnizSuperalgebra.toIsHomSuperalgebra
    (h : IsRightHomLeibnizSuperalgebra 𝒜 mul α) : IsHomSuperalgebra 𝒜 mul α := h.1

theorem IsRightHomLeibnizSuperalgebra.leibniz (h : IsRightHomLeibnizSuperalgebra 𝒜 mul α)
    {j k : ZMod 2} (x : A) {y z : A} (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    mul (mul x y) (α z) = mul (α x) (mul y z) + koszulSign j k • mul (mul x z) (α y) := h.2 x hy hz
end RightDot

/-- Characterization of `IsRightHomLeibnizSuperalgebra` testing the first factor on homogeneous
elements when `[DirectSum.Decomposition 𝒜]`. -/
theorem isRightHomLeibnizSuperalgebra_iff_mem (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsRightHomLeibnizSuperalgebra 𝒜 mul α ↔ IsHomSuperalgebra 𝒜 mul α ∧
      ∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        mul (mul x y) (α z) = mul (α x) (mul y z) + koszulSign j k • mul (mul x z) (α y) := by
  rw [isRightHomLeibnizSuperalgebra_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h i j k x y z _ hy hz ↦ h j k x y z hy hz, fun h j k x y z hy hz ↦ ?_⟩
  rw [← proj_zero_add_proj_one 𝒜 x]
  simp only [map_add, LinearMap.add_apply, smul_add,
    h 0 j k _ y z (proj_mem 𝒜 0 x) hy hz, h 1 j k _ y z (proj_mem 𝒜 1 x) hy hz]; abel

/-- Left Hom-Leibniz superalgebra structures correspond under `LinearMap.flip` to right
Hom-Leibniz superalgebra structures. -/
theorem isRightHomLeibnizSuperalgebra_flip_iff (𝒜 : ZMod 2 → Submodule R A)
    (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsLeftHomLeibnizSuperalgebra 𝒜 mul α ↔ IsRightHomLeibnizSuperalgebra 𝒜 mul.flip α := by
  rw [isLeftHomLeibnizSuperalgebra_iff, isRightHomLeibnizSuperalgebra_iff,
    isHomSuperalgebra_iff, isHomSuperalgebra_iff, isHomogeneousBilinearMap_iff,
    isHomogeneousBilinearMap_iff]
  constructor
  · rintro ⟨⟨hmul, hα, hmap⟩, hleib⟩
    refine ⟨⟨fun i j x y hx hy ↦ ?_, hα, fun x y ↦ hmap y x⟩, fun j k x y z hy hz ↦ ?_⟩
    · rw [LinearMap.flip_apply, add_comm i j]; exact hmul j i y x hy hx
    · simpa only [LinearMap.flip_apply, koszulSign_comm k j] using hleib k j z y x hz hy
  · rintro ⟨⟨hmul, hα, hmap⟩, hleib⟩
    refine ⟨⟨fun i j x y hx hy ↦ ?_, hα, fun x y ↦ hmap y x⟩, fun i j x y z hx hy ↦ ?_⟩
    · simpa only [LinearMap.flip_apply, add_comm j i] using hmul j i y x hy hx
    · simpa only [LinearMap.flip_apply, koszulSign_comm i j] using hleib j i z y x hy hx

/-- On `purelyEvenGrading R A`, `IsRightHomLeibnizSuperalgebra` reduces to multiplicativity of `α`
and the ordinary right Hom-Leibniz identity. -/
theorem isRightHomLeibnizSuperalgebra_purelyEvenGrading_iff (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) :
    IsRightHomLeibnizSuperalgebra (purelyEvenGrading R A) mul α ↔
      (∀ x y : A, α (mul x y) = mul (α x) (α y)) ∧
        ∀ x y z : A, mul (mul x y) (α z) = mul (α x) (mul y z) + mul (mul x z) (α y) := by
  rw [isRightHomLeibnizSuperalgebra_iff, isHomSuperalgebra_iff]
  refine ⟨fun ⟨⟨_, _, hmul⟩, hleib⟩ ↦ ⟨hmul, fun x y z ↦ ?_⟩, fun ⟨hmul, hleib⟩ ↦
      ⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading mul,
        purelyEvenGrading_isHomogeneous_alpha α, hmul⟩, fun j k x y z hy hz ↦ ?_⟩⟩
  · simpa only [koszulSign_zero_left, one_smul] using
      hleib 0 0 x y z (mem_purelyEvenGrading_zero R A y) (mem_purelyEvenGrading_zero R A z)
  · rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
    · simpa only [koszulSign_zero_left, one_smul] using hleib x y z
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals try rw [purelyEven_one_eq_zero hz]
    all_goals simp

/-- An untwisted purely even right Hom-Leibniz superalgebra induces a `RightLeibnizRing A`. -/
@[expose, instance_reducible]
def IsRightHomLeibnizSuperalgebra.toRightLeibnizRing {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsRightHomLeibnizSuperalgebra (purelyEvenGrading R A) mul LinearMap.id) :
    RightLeibnizRing A :=
  let hpe := (isRightHomLeibnizSuperalgebra_purelyEvenGrading_iff mul LinearMap.id).mp h
  { __ := ‹AddCommGroup A›, bracket := fun x y ↦ mul x y,
    add_lie := fun _ _ _ ↦ by simp, lie_add := fun _ _ _ ↦ by simp,
    lie_leibniz := fun x y z ↦ by
      have h0 := hpe.2 x y z; simp only [LinearMap.id_apply] at h0; exact eq_sub_of_add_eq h0.symm }

/-- An untwisted purely even right Hom-Leibniz superalgebra induces a
`RightLeibnizAlgebra R A`. -/
@[expose, instance_reducible]
def IsRightHomLeibnizSuperalgebra.toRightLeibnizAlgebra {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsRightHomLeibnizSuperalgebra (purelyEvenGrading R A) mul LinearMap.id) :
    @RightLeibnizAlgebra R A _ h.toRightLeibnizRing :=
  @RightLeibnizAlgebra.mk R A _ h.toRightLeibnizRing ‹Module R A›
    (fun r x y ↦ by change mul (r • x) y = r • mul x y; simp)
    (fun r x y ↦ by change mul x (r • y) = r • mul x y; simp)

/-- At `α = LinearMap.id` on `purelyEvenGrading R A`, `IsRightHomLeibnizSuperalgebra` holds iff
`mul` realizes a `RightLeibnizAlgebra R A` structure on `A`. -/
theorem isRightHomLeibnizSuperalgebra_purelyEvenGrading_id_iff (mul : A →ₗ[R] A →ₗ[R] A) :
    IsRightHomLeibnizSuperalgebra (purelyEvenGrading R A) mul LinearMap.id ↔
      ∃ (instR : RightLeibnizRing A) (_ : @RightLeibnizAlgebra R A _ instR),
        instR.toAddCommGroup = ‹AddCommGroup A› ∧
          (∀ x y : A, @Bracket.bracket A A instR.toBracket x y = mul x y) := by
  refine ⟨fun h ↦ ⟨h.toRightLeibnizRing, h.toRightLeibnizAlgebra, rfl, fun _ _ ↦ rfl⟩,
    fun ⟨instR, _, hadd, hbr⟩ ↦ ?_⟩
  rw [isRightHomLeibnizSuperalgebra_purelyEvenGrading_iff]
  refine ⟨fun _ _ ↦ rfl, fun x y z ↦ ?_⟩
  have hleib := @RightLeibnizRing.lie_right_leibniz A instR x y z
  cases instR; dsimp only at hadd hbr; cases hadd
  simpa only [LinearMap.id_apply, hbr, add_comm] using hleib

end HomLeibnizDefs

/-- Every `LeftLeibnizAlgebra R L` is an untwisted purely even left Hom-Leibniz superalgebra. -/
theorem isLeftHomLeibnizSuperalgebra_of_leftLeibnizAlgebra (R L : Type*) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    IsLeftHomLeibnizSuperalgebra (purelyEvenGrading R L)
      (LeftLeibnizAlgebra.bracketBil R L) LinearMap.id := by
  rw [isLeftHomLeibnizSuperalgebra_purelyEvenGrading_iff]
  refine ⟨fun _ _ ↦ rfl, fun x y z ↦ ?_⟩
  simp only [LinearMap.id_apply, LeftLeibnizAlgebra.bracketBil_apply]
  exact LeftLeibnizRing.leibniz_lie x y z

/-! ### 2. Characteristic-free derived identities of left Hom-Leibniz superalgebras -/

section LeftHomLeibnizIdentities
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}

/-- In a left Hom-Leibniz superalgebra, `homAssociator mul α x y z` equals
`-(koszulSign i j • mul (α y) (mul x z))` for homogeneous `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
theorem IsLeftHomLeibnizSuperalgebra.homAssociator_eq
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    homAssociator mul α x y z = -(koszulSign i j • mul (α y) (mul x z)) := by
  rw [homAssociator_apply, h.leibniz z hx hy]; abel

/-- First-two-factor symmetrized products annihilate `α z` from the left in any left Hom-Leibniz
superalgebra. -/
theorem IsLeftHomLeibnizSuperalgebra.mul_add_swap_mul_alpha
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    mul (mul x y + koszulSign i j • mul y x) (α z) = 0 := by
  have h1 : mul (mul x y) (α z) = mul (α x) (mul y z) - koszulSign i j • mul (α y) (mul x z) :=
    eq_sub_of_add_eq (h.leibniz z hx hy).symm
  have h2 : mul (mul y x) (α z) = mul (α y) (mul x z) - koszulSign j i • mul (α x) (mul y z) :=
    eq_sub_of_add_eq (h.leibniz z hy hx).symm
  rw [map_add, LinearMap.add_apply, map_units_smul, units_smul_linearMap_apply, h1, h2,
    smul_sub, smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul]
  abel

/-- First-two-factor graded skew-symmetry on left-multiplied `α z`:
`mul (mul y x) (α z) = -(koszulSign i j • mul (mul x y) (α z))`. -/
theorem IsLeftHomLeibnizSuperalgebra.mul_swap_mul_alpha
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    mul (mul y x) (α z) = -(koszulSign i j • mul (mul x y) (α z)) := by
  have h0 := h.mul_add_swap_mul_alpha hy hx z
  rw [map_add, LinearMap.add_apply, map_units_smul, units_smul_linearMap_apply,
    koszulSign_comm j i] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- For every even element `s ∈ 𝒜 0` and all `z : A`, `mul (mul s s) (α z) = 0`. -/
theorem IsLeftHomLeibnizSuperalgebra.mul_self_mul_alpha_of_mem_zero
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {s : A} (hs : s ∈ 𝒜 0) (z : A) :
    mul (mul s s) (α z) = 0 := by
  have hs0 := h.leibniz z hs hs
  rw [koszulSign_zero_left, one_smul] at hs0
  exact right_eq_add.mp hs0

/-- Fourfold cyclic vanishing in a left Hom-Leibniz superalgebra:
`↺_{(x, y, z)} (-1)^(|x||z|) mul (mul (mul x y) (α z)) (α (α w)) = 0`. -/
theorem IsLeftHomLeibnizSuperalgebra.cyclic_mul_alpha_mul_alpha_sq
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) (w : A) :
    koszulSign i k • mul (mul (mul x y) (α z)) (α (α w)) +
      koszulSign j i • mul (mul (mul y z) (α x)) (α (α w)) +
      koszulSign k j • mul (mul (mul z x) (α y)) (α (α w)) = 0 := by
  have hs1 : mul (mul (mul x y) (α z)) (α (α w)) =
      -(koszulSign (i + j) k • mul (mul (α z) (mul x y)) (α (α w))) := by
    rw [h.mul_swap_mul_alpha (h.alpha_mem hz) (h.mul_mem hx hy) (α w), koszulSign_comm k (i + j)]
  have hs2 : mul (mul (α z) (mul x y)) (α (α w)) =
      mul (mul (mul z x) (α y)) (α (α w)) +
        koszulSign k i • mul (mul (α x) (mul z y)) (α (α w)) := by
    rw [h.leibniz y hz hx, map_add, LinearMap.add_apply, map_units_smul,
      units_smul_linearMap_apply]
  have hs3 : mul (mul (α x) (mul z y)) (α (α w)) =
      -(koszulSign i (k + j) • mul (mul (mul z y) (α x)) (α (α w))) := by
    rw [h.mul_swap_mul_alpha (h.mul_mem hz hy) (h.alpha_mem hx) (α w), koszulSign_comm (k + j) i]
  have hs4 : mul (mul (mul z y) (α x)) (α (α w)) =
      -(koszulSign j k • mul (mul (mul y z) (α x)) (α (α w))) := by
    rw [h.mul_swap_mul_alpha hy hz x, map_neg, LinearMap.neg_apply, map_units_smul,
      units_smul_linearMap_apply]
  have hc1 : koszulSign i k * koszulSign (i + j) k = koszulSign k j := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
  have hc2 : koszulSign i k * (koszulSign (i + j) k * (koszulSign k i *
      (koszulSign i (k + j) * koszulSign j k))) = koszulSign j i := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
  rw [hs1, hs2, hs3, hs4]
  simp only [smul_add, smul_neg, neg_neg, smul_smul, hc1, hc2]
  abel

section DecompositionIdentities
variable [DirectSum.Decomposition 𝒜]

/-- Unnormalized supercommutator identity
`mul (unnormSuperComm 𝒜 mul x y) (α z) = 2 • mul (mul x y) (α z)` for homogeneous `x, y`. -/
theorem IsLeftHomLeibnizSuperalgebra.unnormSuperComm_mul_alpha
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    mul (unnormSuperComm 𝒜 mul x y) (α z) = (2 : R) • mul (mul x y) (α z) := by
  rw [unnormSuperComm_apply_of_mem 𝒜 mul hx hy, map_sub, LinearMap.sub_apply,
    map_units_smul, units_smul_linearMap_apply, h.mul_swap_mul_alpha hx hy z,
    smul_neg, smul_smul, koszulSign_mul_self, one_smul, sub_neg_eq_add, two_smul]

/-- Left-twisted supercommutator derivation identity in a left Hom-Leibniz superalgebra:
`mul (α x) (unnormSuperComm 𝒜 mul y z) = unnormSuperComm 𝒜 mul (mul x y) (α z) +
koszulSign i j • unnormSuperComm 𝒜 mul (α y) (mul x z)`. -/
theorem IsLeftHomLeibnizSuperalgebra.alpha_mul_unnormSuperComm
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    mul (α x) (unnormSuperComm 𝒜 mul y z) =
      unnormSuperComm 𝒜 mul (mul x y) (α z) +
        koszulSign i j • unnormSuperComm 𝒜 mul (α y) (mul x z) := by
  have hhom : ∀ {k : ZMod 2} {w : A}, w ∈ 𝒜 k →
      mul (α x) (unnormSuperComm 𝒜 mul y w) =
        unnormSuperComm 𝒜 mul (mul x y) (α w) +
          koszulSign i j • unnormSuperComm 𝒜 mul (α y) (mul x w) := fun {k w} hw ↦ by
    rw [unnormSuperComm_apply_of_mem 𝒜 mul hy hw, map_sub, map_units_smul,
      h.leibniz w hx hy, h.leibniz y hx hw,
      unnormSuperComm_apply_of_mem 𝒜 mul (h.mul_mem hx hy) (h.alpha_mem hw),
      unnormSuperComm_apply_of_mem 𝒜 mul (h.alpha_mem hy) (h.mul_mem hx hw)]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show koszulSign j k * koszulSign i k = koszulSign (i + j) k by
        rw [koszulSign_add_left, mul_comm],
      show koszulSign i j * koszulSign j (i + k) = koszulSign j k by
        rw [koszulSign_add_right, koszulSign_comm j i, ← mul_assoc, koszulSign_mul_self, one_mul]]
    abel
  rw [← proj_zero_add_proj_one 𝒜 z]
  simp only [map_add, smul_add, hhom (proj_mem 𝒜 0 z), hhom (proj_mem 𝒜 1 z)]
  abel

/-- Every left Hom-Leibniz superalgebra induces a Hom-Akivis superalgebra on
`(unnormSuperComm 𝒜 mul, homAssociator mul α, α)`. -/
theorem IsLeftHomLeibnizSuperalgebra.isHomAkivisSuperalgebra
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsHomAkivisSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) (homAssociator mul α) α :=
  h.toIsHomSuperalgebra.isHomAkivisSuperalgebra_unnormSuperComm_homAssociator 𝒜

/-- In a left Hom-Leibniz superalgebra, the Koszul-signed Hom-super-Jacobian of
`unnormSuperComm 𝒜 mul` equals `↺_{(x, y, z)} (-1)^(|x||z|) mul (mul x y) (α z)`. -/
theorem IsLeftHomLeibnizSuperalgebra.koszulSign_smul_homSuperJacobianHom_eq
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • homSuperJacobianHom i j k (unnormSuperComm 𝒜 mul) α x y z =
      koszulSign i k • mul (mul x y) (α z) + koszulSign j i • mul (mul y z) (α x) +
        koszulSign k j • mul (mul z x) (α y) := by
  have hpair : ∀ {p q r : ZMod 2} {a b c : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → c ∈ 𝒜 r →
      koszulSign p r • homAssociator mul α a b c -
          koszulSign (q + r) p • homAssociator mul α b a c =
        koszulSign p r • mul (mul a b) (α c) := fun {p q r a b c} ha hb _ ↦ by
    have hs : koszulSign (q + r) p * koszulSign q p = koszulSign p r := by
      rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
        rcases eq_zero_or_eq_one r with rfl | rfl <;> decide
    rw [h.homAssociator_eq ha hb c, h.homAssociator_eq hb ha c, smul_neg, smul_neg,
      smul_smul, smul_smul, hs, ← smul_smul, h.leibniz c ha hb, smul_add]
    abel
  rw [homSuperJacobianHom_unnormSuperComm_eq_homAssociator h.isHomogeneous_mul
    h.isHomogeneous_alpha hx hy hz, homAkivisAssocCyclic_apply]
  have hgrp : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : A,
      a₁ + b₁ + c₁ - (a₂ + b₂ + c₂) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) := fun _ _ _ _ _ _ ↦ by abel
  rw [hgrp, hpair hx hy hz, hpair hy hz hx, hpair hz hx hy]

/-- A left Hom-Leibniz superalgebra is Hom-Lie-admissible if and only if the Koszul-signed
cyclic sum `↺_{(x, y, z)} (-1)^(|x||z|) mul (mul x y) (α z)` vanishes on all homogeneous
triples. -/
theorem IsLeftHomLeibnizSuperalgebra.isHomLieAdmissibleSuper_iff
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsHomLieAdmissibleSuper 𝒜 mul α ↔
      ∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        koszulSign i k • mul (mul x y) (α z) + koszulSign j i • mul (mul y z) (α x) +
          koszulSign k j • mul (mul z x) (α y) = 0 := by
  rw [isHomLieAdmissibleSuper_iff_homSuperJacobianHom]
  refine ⟨fun ⟨_, hjac⟩ i j k x y z hx hy hz ↦ ?_, fun hcyc ↦ ⟨h.toIsHomSuperalgebra, ?_⟩⟩
  · rw [← h.koszulSign_smul_homSuperJacobianHom_eq hx hy hz, hjac i j k x y z hx hy hz, smul_zero]
  · intro i j k x y z hx hy hz
    rw [← koszulSign_smul_eq_zero_iff i k, h.koszulSign_smul_homSuperJacobianHom_eq hx hy hz]
    exact hcyc i j k x y z hx hy hz

end DecompositionIdentities
end LeftHomLeibnizIdentities

/-! ### 3. Hom-Lie-Yamaguti superalgebras and the left Hom-Leibniz construction -/

section HomLieYamagutiSuperalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Graded skew-symmetry of an `R`-trilinear map `tern` in its first two arguments:
`tern x y z = -(koszulSign i j • tern y x z)` for homogeneous `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
@[expose] def IsHomTernarySkewFirstTwo (𝒜 : ZMod 2 → Submodule R A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄ (z : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
    tern x y z = -(koszulSign i j • tern y x z)

/-- Explicit-binder characterization of `IsHomTernarySkewFirstTwo`. -/
theorem isHomTernarySkewFirstTwo_iff {𝒜 : ZMod 2 → Submodule R A}
    {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} :
    IsHomTernarySkewFirstTwo 𝒜 tern ↔ ∀ (i j : ZMod 2) (x y z : A),
      x ∈ 𝒜 i → y ∈ 𝒜 j → tern x y z = -(koszulSign i j • tern y x z) :=
  ⟨fun h _ _ _ _ z hx hy ↦ h z hx hy, fun h _ _ _ _ z hx hy ↦ h _ _ _ _ z hx hy⟩

/-- Characterization of `IsHomTernarySkewFirstTwo` testing the third factor on homogeneous
elements when `[DirectSum.Decomposition 𝒜]`. -/
theorem isHomTernarySkewFirstTwo_iff_mem (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsHomTernarySkewFirstTwo 𝒜 tern ↔ ∀ (i j k : ZMod 2) (x y z : A),
      x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → tern x y z = -(koszulSign i j • tern y x z) := by
  rw [isHomTernarySkewFirstTwo_iff]
  refine ⟨fun h i j _ x y z hx hy _ ↦ h i j x y z hx hy, fun h i j x y z hx hy ↦ ?_⟩
  rw [← proj_zero_add_proj_one 𝒜 z]
  simp only [map_add, smul_add, neg_add, h i j 0 x y _ hx hy (proj_mem 𝒜 0 z),
    h i j 1 x y _ hx hy (proj_mem 𝒜 1 z)]

/-- A multiplicative Hom-Lie-Yamaguti superalgebra `(A, 𝒜, br, tern, α)` over `R`. -/
@[expose] def IsHomLieYamagutiSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    (br : A →ₗ[R] A →ₗ[R] A) (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  IsBinaryTernaryHomSuperalgebra 𝒜 br tern α ∧ IsSuperSkewBilin 𝒜 br ∧
    IsHomTernarySkewFirstTwo 𝒜 tern ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      koszulSign i k • (br (br x y) (α z) + tern x y z) +
        koszulSign j i • (br (br y z) (α x) + tern y z x) +
        koszulSign k j • (br (br z x) (α y) + tern z x y) = 0) ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄ (u : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      koszulSign i k • tern (br x y) (α z) (α u) +
        koszulSign j i • tern (br y z) (α x) (α u) +
        koszulSign k j • tern (br z x) (α y) (α u) = 0) ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y u : A⦄ (v : A), x ∈ 𝒜 i → y ∈ 𝒜 j → u ∈ 𝒜 k →
      tern (α x) (α y) (br u v) =
        br (tern x y u) (α (α v)) + koszulSign k (i + j) • br (α (α u)) (tern x y v)) ∧
    (∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : A⦄ (w : A),
      x ∈ 𝒜 i → y ∈ 𝒜 j → u ∈ 𝒜 k → v ∈ 𝒜 l →
        tern (α (α x)) (α (α y)) (tern u v w) =
          tern (tern x y u) (α (α v)) (α (α w)) +
            koszulSign k (i + j) • tern (α (α u)) (tern x y v) (α (α w)) +
            koszulSign (i + j) (k + l) • tern (α (α u)) (α (α v)) (tern x y w))

/-- Explicit-binder characterization of `IsHomLieYamagutiSuperalgebra`. -/
theorem isHomLieYamagutiSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {br : A →ₗ[R] A →ₗ[R] A} {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomLieYamagutiSuperalgebra 𝒜 br tern α ↔ IsBinaryTernaryHomSuperalgebra 𝒜 br tern α ∧
      IsSuperSkewBilin 𝒜 br ∧ IsHomTernarySkewFirstTwo 𝒜 tern ∧
      (∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        koszulSign i k • (br (br x y) (α z) + tern x y z) +
          koszulSign j i • (br (br y z) (α x) + tern y z x) +
          koszulSign k j • (br (br z x) (α y) + tern z x y) = 0) ∧
      (∀ (i j k : ZMod 2) (x y z u : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        koszulSign i k • tern (br x y) (α z) (α u) +
          koszulSign j i • tern (br y z) (α x) (α u) +
          koszulSign k j • tern (br z x) (α y) (α u) = 0) ∧
      (∀ (i j k : ZMod 2) (x y u v : A), x ∈ 𝒜 i → y ∈ 𝒜 j → u ∈ 𝒜 k →
        tern (α x) (α y) (br u v) =
          br (tern x y u) (α (α v)) + koszulSign k (i + j) • br (α (α u)) (tern x y v)) ∧
      (∀ (i j k l : ZMod 2) (x y u v w : A),
        x ∈ 𝒜 i → y ∈ 𝒜 j → u ∈ 𝒜 k → v ∈ 𝒜 l →
          tern (α (α x)) (α (α y)) (tern u v w) =
            tern (tern x y u) (α (α v)) (α (α w)) +
              koszulSign k (i + j) • tern (α (α u)) (tern x y v) (α (α w)) +
              koszulSign (i + j) (k + l) • tern (α (α u)) (α (α v)) (tern x y w)) :=
  ⟨fun ⟨h1, h2, h3, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, fun _ _ _ _ _ _ hx hy hz ↦ h5 hx hy hz,
      fun _ _ _ _ _ _ u hx hy hz ↦ h6 u hx hy hz, fun _ _ _ _ _ _ v hx hy hu ↦ h7 v hx hy hu,
      fun _ _ _ _ _ _ _ _ w hx hy hu hv ↦ h8 w hx hy hu hv⟩,
   fun ⟨h1, h2, h3, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3,
      fun _ _ _ _ _ _ hx hy hz ↦ h5 _ _ _ _ _ _ hx hy hz,
      fun _ _ _ _ _ _ u hx hy hz ↦ h6 _ _ _ _ _ _ u hx hy hz,
      fun _ _ _ _ _ _ v hx hy hu ↦ h7 _ _ _ _ _ _ v hx hy hu,
      fun _ _ _ _ _ _ _ _ w hx hy hu hv ↦ h8 _ _ _ _ _ _ _ _ w hx hy hu hv⟩⟩

section HomLieYamagutiDot
variable {𝒜 : ZMod 2 → Submodule R A} {br : A →ₗ[R] A →ₗ[R] A}
variable {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsHomLieYamagutiSuperalgebra.toIsBinaryTernaryHomSuperalgebra
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) :
    IsBinaryTernaryHomSuperalgebra 𝒜 br tern α := h.1

theorem IsHomLieYamagutiSuperalgebra.isSuperSkewBilin
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) : IsSuperSkewBilin 𝒜 br := h.2.1

theorem IsHomLieYamagutiSuperalgebra.tern_skew
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) : IsHomTernarySkewFirstTwo 𝒜 tern := h.2.2.1

theorem IsHomLieYamagutiSuperalgebra.shly5
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • (br (br x y) (α z) + tern x y z) +
      koszulSign j i • (br (br y z) (α x) + tern y z x) +
      koszulSign k j • (br (br z x) (α y) + tern z x y) = 0 := h.2.2.2.1 hx hy hz

theorem IsHomLieYamagutiSuperalgebra.shly6
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) {i j k : ZMod 2} {x y z : A} (u : A)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • tern (br x y) (α z) (α u) +
      koszulSign j i • tern (br y z) (α x) (α u) +
      koszulSign k j • tern (br z x) (α y) (α u) = 0 := h.2.2.2.2.1 u hx hy hz

theorem IsHomLieYamagutiSuperalgebra.shly7
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) {i j k : ZMod 2} {x y u : A} (v : A)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hu : u ∈ 𝒜 k) :
    tern (α x) (α y) (br u v) =
      br (tern x y u) (α (α v)) + koszulSign k (i + j) • br (α (α u)) (tern x y v) :=
  h.2.2.2.2.2.1 v hx hy hu

theorem IsHomLieYamagutiSuperalgebra.shly8
    (h : IsHomLieYamagutiSuperalgebra 𝒜 br tern α) {i j k l : ZMod 2} {x y u v : A} (w : A)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hu : u ∈ 𝒜 k) (hv : v ∈ 𝒜 l) :
    tern (α (α x)) (α (α y)) (tern u v w) =
      tern (tern x y u) (α (α v)) (α (α w)) +
        koszulSign k (i + j) • tern (α (α u)) (tern x y v) (α (α w)) +
        koszulSign (i + j) (k + l) • tern (α (α u)) (α (α v)) (tern x y w) :=
  h.2.2.2.2.2.2 w hx hy hu hv
end HomLieYamagutiDot

/-- Characterization of `IsHomLieYamagutiSuperalgebra` when `[DirectSum.Decomposition 𝒜]`
quantifying `u`, `v`, and `w` over homogeneous elements as well. -/
theorem isHomLieYamagutiSuperalgebra_iff_mem (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (br : A →ₗ[R] A →ₗ[R] A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieYamagutiSuperalgebra 𝒜 br tern α ↔
      IsBinaryTernaryHomSuperalgebra 𝒜 br tern α ∧ IsSuperSkewBilin 𝒜 br ∧
        IsHomTernarySkewFirstTwo 𝒜 tern ∧
        (∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
          koszulSign i k • (br (br x y) (α z) + tern x y z) +
            koszulSign j i • (br (br y z) (α x) + tern y z x) +
            koszulSign k j • (br (br z x) (α y) + tern z x y) = 0) ∧
        (∀ (i j k l : ZMod 2) (x y z u : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → u ∈ 𝒜 l →
          koszulSign i k • tern (br x y) (α z) (α u) +
            koszulSign j i • tern (br y z) (α x) (α u) +
            koszulSign k j • tern (br z x) (α y) (α u) = 0) ∧
        (∀ (i j k l : ZMod 2) (x y u v : A), x ∈ 𝒜 i → y ∈ 𝒜 j → u ∈ 𝒜 k → v ∈ 𝒜 l →
          tern (α x) (α y) (br u v) =
            br (tern x y u) (α (α v)) + koszulSign k (i + j) • br (α (α u)) (tern x y v)) ∧
        (∀ (i j k l m : ZMod 2) (x y u v w : A),
          x ∈ 𝒜 i → y ∈ 𝒜 j → u ∈ 𝒜 k → v ∈ 𝒜 l → w ∈ 𝒜 m →
            tern (α (α x)) (α (α y)) (tern u v w) =
              tern (tern x y u) (α (α v)) (α (α w)) +
                koszulSign k (i + j) • tern (α (α u)) (tern x y v) (α (α w)) +
                koszulSign (i + j) (k + l) • tern (α (α u)) (α (α v)) (tern x y w)) := by
  rw [isHomLieYamagutiSuperalgebra_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr
      ⟨fun h i j k _ x y z u hx hy hz _ ↦ h i j k x y z u hx hy hz,
        fun h i j k x y z u hx hy hz ↦ ?_⟩
      (and_congr
        ⟨fun h i j k _ x y u v hx hy hu _ ↦ h i j k x y u v hx hy hu,
          fun h i j k x y u v hx hy hu ↦ ?_⟩
        ⟨fun h i j k l _ x y u v w hx hy hu hv _ ↦ h i j k l x y u v w hx hy hu hv,
          fun h i j k l x y u v w hx hy hu hv ↦ ?_⟩)
  · rw [← proj_zero_add_proj_one 𝒜 u]; simp only [map_add, smul_add]
    have hsum : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : A,
        a₁ + a₂ + (b₁ + b₂) + (c₁ + c₂) = (a₁ + b₁ + c₁) + (a₂ + b₂ + c₂) :=
      fun _ _ _ _ _ _ ↦ by abel
    rw [hsum, h i j k 0 x y z _ hx hy hz (proj_mem 𝒜 0 u),
      h i j k 1 x y z _ hx hy hz (proj_mem 𝒜 1 u), add_zero]
  · rw [← proj_zero_add_proj_one 𝒜 v]
    simp only [map_add, smul_add, h i j k 0 x y u _ hx hy hu (proj_mem 𝒜 0 v),
      h i j k 1 x y u _ hx hy hu (proj_mem 𝒜 1 v)]; abel
  · rw [← proj_zero_add_proj_one 𝒜 w]
    simp only [map_add, smul_add, h i j k l 0 x y u v _ hx hy hu hv (proj_mem 𝒜 0 w),
      h i j k l 1 x y u v _ hx hy hu hv (proj_mem 𝒜 1 w)]; abel

/-- A Hom-Lie-Yamaguti superalgebra with vanishing ternary bracket is precisely a Hom-Lie
superalgebra. -/
theorem isHomLieYamagutiSuperalgebra_zero_tern_iff (𝒜 : ZMod 2 → Submodule R A)
    (br : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieYamagutiSuperalgebra 𝒜 br 0 α ↔ IsHomLieSuperalgebra 𝒜 br α := by
  rw [isHomLieYamagutiSuperalgebra_iff, isHomLieSuperalgebra_iff,
    isBinaryTernaryHomSuperalgebra_iff, isTernaryHomSuperalgebra_iff,
    isHomTernarySkewFirstTwo_iff]
  refine ⟨fun ⟨⟨hbr, _⟩, hskew, _, h5, _, _, _⟩ ↦ ⟨hbr, hskew, fun i j k x y z hx hy hz ↦ ?_⟩,
    fun ⟨hbr, hskew, hjac⟩ ↦ ⟨⟨hbr, IsHomogeneousTrilinearMap.zero 𝒜 0, hbr.isHomogeneous_alpha,
      fun _ _ _ ↦ by simp⟩, hskew, fun _ _ _ _ _ _ _ ↦ by simp, fun i j k x y z hx hy hz ↦ ?_,
      fun _ _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩⟩
  · have h0 := h5 i j k x y z hx hy hz
    simp only [LinearMap.zero_apply, add_zero, koszulSign_comm j i, koszulSign_comm k j] at h0
    rwa [← koszulSign_smul_eq_zero_iff i k,
      PaperLib.HomSuperalgebra.koszulSign_smul_homSuperJacobianHom_eq]
  · simp only [LinearMap.zero_apply, add_zero]
    have h0 := congrArg (koszulSign i k • ·) (hjac i j k x y z hx hy hz)
    rwa [smul_zero, PaperLib.HomSuperalgebra.koszulSign_smul_homSuperJacobianHom_eq,
      koszulSign_comm i j, koszulSign_comm j k] at h0

/-- On `purelyEvenGrading R A`, `IsHomLieYamagutiSuperalgebra` reduces to the defining identities
`(HLY1)`–`(HLY8)` of an ordinary Hom-Lie-Yamaguti algebra. -/
theorem isHomLieYamagutiSuperalgebra_purelyEvenGrading_iff (br : A →ₗ[R] A →ₗ[R] A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieYamagutiSuperalgebra (purelyEvenGrading R A) br tern α ↔
      (∀ x y : A, α (br x y) = br (α x) (α y)) ∧
      (∀ x y z : A, α (tern x y z) = tern (α x) (α y) (α z)) ∧
      (∀ x y : A, br x y = -br y x) ∧
      (∀ x y z : A, tern x y z = -tern y x z) ∧
      (∀ x y z : A, (br (br x y) (α z) + tern x y z) +
        (br (br y z) (α x) + tern y z x) + (br (br z x) (α y) + tern z x y) = 0) ∧
      (∀ x y z u : A, tern (br x y) (α z) (α u) + tern (br y z) (α x) (α u) +
        tern (br z x) (α y) (α u) = 0) ∧
      (∀ x y u v : A, tern (α x) (α y) (br u v) =
        br (tern x y u) (α (α v)) + br (α (α u)) (tern x y v)) ∧
      (∀ x y u v w : A, tern (α (α x)) (α (α y)) (tern u v w) =
        tern (tern x y u) (α (α v)) (α (α w)) +
          tern (α (α u)) (tern x y v) (α (α w)) +
          tern (α (α u)) (α (α v)) (tern x y w)) := by
  rw [isHomLieYamagutiSuperalgebra_iff, isBinaryTernaryHomSuperalgebra_iff,
    isHomSuperalgebra_iff, isTernaryHomSuperalgebra_iff, isSuperSkewBilin_purelyEvenGrading_iff,
    isHomTernarySkewFirstTwo_iff]
  refine ⟨fun ⟨⟨⟨_, _, hbr⟩, ⟨_, _, htern⟩⟩, hskew, htskew, h5, h6, h7, h8⟩ ↦
      ⟨hbr, htern, hskew, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z u ↦ ?_,
        fun x y u v ↦ ?_, fun x y u v w ↦ ?_⟩,
    fun ⟨hbr, htern, hskew, htskew, h5, h6, h7, h8⟩ ↦
      ⟨⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading br,
          purelyEvenGrading_isHomogeneous_alpha α, hbr⟩,
        ⟨isHomogeneousTrilinearMap_zero_purelyEvenGrading tern,
          purelyEvenGrading_isHomogeneous_alpha α, htern⟩⟩,
        hskew, fun i j x y z hx hy ↦ ?_, fun i j k x y z hx hy hz ↦ ?_,
        fun i j k x y z u hx hy hz ↦ ?_, fun i j k x y u v hx hy hu ↦ ?_,
        fun i j k l x y u v w hx hy hu hv ↦ ?_⟩⟩
  · simpa only [koszulSign_zero_left, one_smul] using
      htskew 0 0 x y z (mem_purelyEvenGrading_zero R A x) (mem_purelyEvenGrading_zero R A y)
  · simpa only [koszulSign_zero_left, one_smul] using
      h5 0 0 0 x y z (mem_purelyEvenGrading_zero R A x) (mem_purelyEvenGrading_zero R A y)
        (mem_purelyEvenGrading_zero R A z)
  · simpa only [koszulSign_zero_left, one_smul] using
      h6 0 0 0 x y z u (mem_purelyEvenGrading_zero R A x) (mem_purelyEvenGrading_zero R A y)
        (mem_purelyEvenGrading_zero R A z)
  · simpa only [koszulSign_zero_left, koszulSign_zero_right, one_smul] using
      h7 0 0 0 x y u v (mem_purelyEvenGrading_zero R A x) (mem_purelyEvenGrading_zero R A y)
        (mem_purelyEvenGrading_zero R A u)
  · simpa only [koszulSign_zero_left, koszulSign_zero_right, add_zero, one_smul] using
      h8 0 0 0 0 x y u v w (mem_purelyEvenGrading_zero R A x) (mem_purelyEvenGrading_zero R A y)
        (mem_purelyEvenGrading_zero R A u) (mem_purelyEvenGrading_zero R A v)
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simpa only [koszulSign_zero_left, one_smul] using htskew x y z
    all_goals try rw [purelyEven_one_eq_zero hx]
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals simp
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · simpa only [koszulSign_zero_left, one_smul] using h5 x y z
    all_goals try rw [purelyEven_one_eq_zero hx]
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals try rw [purelyEven_one_eq_zero hz]
    all_goals simp
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · simpa only [koszulSign_zero_left, one_smul] using h6 x y z u
    all_goals try rw [purelyEven_one_eq_zero hx]
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals try rw [purelyEven_one_eq_zero hz]
    all_goals simp
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · simpa only [koszulSign_zero_left, koszulSign_zero_right, one_smul] using h7 x y u v
    all_goals try rw [purelyEven_one_eq_zero hx]
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals try rw [purelyEven_one_eq_zero hu]
    all_goals simp
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl
    · simpa only [koszulSign_zero_left, koszulSign_zero_right, add_zero, one_smul] using
        h8 x y u v w
    all_goals try rw [purelyEven_one_eq_zero hx]
    all_goals try rw [purelyEven_one_eq_zero hy]
    all_goals try rw [purelyEven_one_eq_zero hu]
    all_goals try rw [purelyEven_one_eq_zero hv]
    all_goals simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- The canonical Yamaguti ternary bracket `(x, y, z) ↦ -(mul (mul x y) (α z))` associated to
a bilinear product `mul` and twisting map `α`. -/
@[expose] def yamagutiTernary (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x := LinearMap.mk₂ R (fun y z ↦ -(mul (mul x y) (α z)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, neg_add])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_neg])
    (fun _ _ _ ↦ by simp only [map_add, neg_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_neg])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, neg_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_neg, RingHom.id_apply]

@[simp, grind =] theorem yamagutiTernary_apply (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (x y z : A) : yamagutiTernary mul α x y z = -(mul (mul x y) (α z)) := rfl

/-- `yamagutiTernary mul α` is an even trilinear map whenever `mul` and `α` are even. -/
theorem isHomogeneousTrilinearMap_yamagutiTernary {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul)
    (hα : LinearMap.IsHomogeneous α 𝒜 𝒜 0) :
    IsHomogeneousTrilinearMap 𝒜 0 (yamagutiTernary mul α) := by
  intro i j k x y z hx hy hz
  rw [yamagutiTernary_apply, add_zero]
  have hxy : mul x y ∈ 𝒜 (i + j) := by simpa only [add_zero] using hmul hx hy
  have hαz : α z ∈ 𝒜 k := by simpa only [add_zero] using hα.map_mem hz
  exact neg_mem (by simpa only [add_zero] using hmul hxy hαz)

/-- In a multiplicative Hom-superalgebra, `yamagutiTernary mul α` forms a multiplicative ternary
Hom-superalgebra with the same twisting map `α`. -/
theorem IsHomSuperalgebra.isTernaryHomSuperalgebra_yamagutiTernary {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (h : IsHomSuperalgebra 𝒜 mul α) :
    IsTernaryHomSuperalgebra 𝒜 (yamagutiTernary mul α) α :=
  ⟨isHomogeneousTrilinearMap_yamagutiTernary h.isHomogeneous_mul h.isHomogeneous_alpha,
    h.isHomogeneous_alpha,
    fun x y z ↦ by simp only [yamagutiTernary_apply, map_neg, h.map_mul]⟩

/-- In a left Hom-Leibniz superalgebra, `yamagutiTernary mul α` expresses as a difference of
Hom-associators: `yamagutiTernary mul α x y z = (-1)^(|x||y|) homAssociator mul α y x z -
homAssociator mul α x y z`. -/
theorem IsLeftHomLeibnizSuperalgebra.yamagutiTernary_eq_homAssociator_sub
    {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    yamagutiTernary mul α x y z =
      koszulSign i j • homAssociator mul α y x z - homAssociator mul α x y z := by
  rw [yamagutiTernary_apply, h.homAssociator_eq hy hx z, h.homAssociator_eq hx hy z,
    smul_neg, smul_smul, koszulSign_comm i j, koszulSign_mul_self, one_smul,
    sub_neg_eq_add, h.leibniz z hx hy, koszulSign_comm i j]
  abel

/-- When `2` is invertible in `R`, `yamagutiTernary mul α x y z` equals
`-⅟(2 : R) • mul (unnormSuperComm 𝒜 mul x y) (α z)`. -/
theorem IsLeftHomLeibnizSuperalgebra.yamagutiTernary_eq_neg_half_unnormSuperComm
    {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜] [Invertible (2 : R)]
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    yamagutiTernary mul α x y z = -⅟(2 : R) • mul (unnormSuperComm 𝒜 mul x y) (α z) := by
  rw [yamagutiTernary_apply, h.unnormSuperComm_mul_alpha hx hy z, smul_smul, neg_mul,
    invOf_mul_self, neg_one_smul]

/-- Every multiplicative left Hom-Leibniz superalgebra over an arbitrary commutative ring `R`
carries a canonical Hom-Lie-Yamaguti superalgebra structure with binary bracket
`unnormSuperComm 𝒜 mul` and ternary bracket `yamagutiTernary mul α`. -/
theorem IsLeftHomLeibnizSuperalgebra.isHomLieYamagutiSuperalgebra
    {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsLeftHomLeibnizSuperalgebra 𝒜 mul α) :
    IsHomLieYamagutiSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) (yamagutiTernary mul α) α := by
  refine ⟨⟨h.toIsHomSuperalgebra.isHomSuperalgebra_unnormSuperComm 𝒜,
      h.toIsHomSuperalgebra.isTernaryHomSuperalgebra_yamagutiTernary⟩,
    isSuperSkewBilin_unnormSuperComm 𝒜 mul, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j x y z hx hy
    simp only [yamagutiTernary_apply, h.mul_swap_mul_alpha hx hy z, neg_neg,
      smul_smul, koszulSign_mul_self, one_smul]
  · intro i j k x y z hx hy hz
    have hJ := h.koszulSign_smul_homSuperJacobianHom_eq hx hy hz
    rw [PaperLib.HomSuperalgebra.koszulSign_smul_homSuperJacobianHom_eq, koszulSign_comm i j,
      koszulSign_comm j k] at hJ
    simp only [yamagutiTernary_apply, smul_add, smul_neg]
    have hsplit : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : A,
        (a₁ + -a₂) + (b₁ + -b₂) + (c₁ + -c₂) = (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) :=
      fun _ _ _ _ _ _ ↦ by abel
    rw [hsplit, hJ, sub_self]
  · intro i j k x y z u hx hy hz
    have hsmul : ∀ (s : ℤˣ) (a : A), s • ((2 : R) • a) = (2 : R) • (s • a) := fun s a ↦ by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    simp only [yamagutiTernary_apply, h.unnormSuperComm_mul_alpha hx hy z,
      h.unnormSuperComm_mul_alpha hy hz x, h.unnormSuperComm_mul_alpha hz hx y,
      map_smul, LinearMap.smul_apply, smul_neg, hsmul]
    rw [← neg_add, ← neg_add, ← smul_add, ← smul_add,
      h.cyclic_mul_alpha_mul_alpha_sq hx hy hz u, smul_zero, neg_zero]
  · intro i j k x y u v hx hy hu
    have hcom := (h.toIsHomSuperalgebra.isHomSuperalgebra_unnormSuperComm 𝒜).map_mul u v
    rw [yamagutiTernary_apply, ← h.map_mul x y, hcom,
      h.alpha_mul_unnormSuperComm (h.mul_mem hx hy) (h.alpha_mem hu) (α v), neg_add,
      koszulSign_comm (i + j) k]
    simp only [yamagutiTernary_apply, map_neg, LinearMap.neg_apply]
    rcases Int.units_eq_one_or (koszulSign k (i + j)) with hs | hs <;> simp [hs]
  · intro i j k l x y u v w hx hy hu hv
    simp only [yamagutiTernary_apply, map_neg, LinearMap.neg_apply, neg_neg]
    rw [← h.map_mul (α x) (α y), ← h.map_mul x y, h.map_mul (mul u v) (α w),
      h.leibniz (α (α w)) (h.alpha_mem (h.mul_mem hx hy)) (h.alpha_mem (h.mul_mem hu hv)),
      h.map_mul u v, h.leibniz (α v) (h.mul_mem hx hy) (h.alpha_mem hu),
      map_add, LinearMap.add_apply, map_units_smul, units_smul_linearMap_apply,
      koszulSign_comm (i + j) k, h.map_mul (α u) (α v), ← h.map_mul (mul x y) (α w)]

end HomLieYamagutiSuperalgebra
end PaperLib.HomSuperalgebra
