module

public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Monoid

/-!
# The Zero-Hecke Algebra, Complement Symmetry, and Bruhat Möbius Transitions

For a Coxeter matrix `M` on `B` and commutative semiring `R`, the **0-Hecke algebra**
`PaperLib.ZeroHeckeAlgebra M R := MonoidAlgebra R (PaperLib.ZeroHeckeMonoid M)` has Demazure basis
`PaperLib.ZeroHeckeAlgebra.piW cs`. Over a commutative ring `R`, `PaperLib.ZeroHeckeAlgebra.barPi`
and `PaperLib.ZeroHeckeAlgebra.hatPi` yield the involutive complement
`PaperLib.ZeroHeckeAlgebra.complementEquiv M R` and dual Bruhat bases
`PaperLib.ZeroHeckeAlgebra.barPiW cs` and `PaperLib.ZeroHeckeAlgebra.hatPiW cs`.

## Main definitions

* `PaperLib.ZeroHeckeAlgebra`, `PaperLib.ZeroHeckeAlgebra.ofMonoid`,
  `PaperLib.ZeroHeckeAlgebra.pi`, `PaperLib.ZeroHeckeAlgebra.lift`,
  `PaperLib.ZeroHeckeAlgebra.piW`, `PaperLib.ZeroHeckeAlgebra.basisPiW`:
  presented 0-Hecke algebra, generators, universal property, and Demazure basis.
* `PaperLib.ZeroHeckeAlgebra.reverseOp`, `PaperLib.ZeroHeckeAlgebra.reverse`,
  `PaperLib.ZeroHeckeAlgebra.ringMap`, `PaperLib.ZeroHeckeAlgebra.map`,
  `PaperLib.ZeroHeckeAlgebra.baseChangeAlgEquiv`, `PaperLib.ZeroHeckeAlgebra.parabolic`,
  `PaperLib.ZeroHeckeAlgebra.parabolicBasis`, `PaperLib.ZeroHeckeAlgebra.parabolicAlgEquiv`:
  reversal anti-involution, scalar base change, and standard parabolic subalgebras.
* `PaperLib.CoxeterSystem.bruhatIicFinset`, `PaperLib.ZeroHeckeAlgebra.barPi`,
  `PaperLib.ZeroHeckeAlgebra.hatPi`, `PaperLib.ZeroHeckeAlgebra.complementEquiv`,
  `PaperLib.ZeroHeckeAlgebra.hatPiW`, `PaperLib.ZeroHeckeAlgebra.barPiW`,
  `PaperLib.ZeroHeckeAlgebra.basisHatPiW`, `PaperLib.ZeroHeckeAlgebra.basisBarPiW`:
  Bruhat lower intervals, complementary generators, complement involution, and dual bases.

## Main results

* `PaperLib.ZeroHeckeAlgebra.pi_mul_self`, `PaperLib.ZeroHeckeAlgebra.prod_map_pi_braidWord`,
  `PaperLib.ZeroHeckeAlgebra.existsUnique_lift`, `PaperLib.ZeroHeckeAlgebra.piW_mul_piW`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_piW_of_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.piW_mul_pi_of_isRightDescent`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_piW_of_not_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.piW_mul_pi_of_not_isRightDescent`,
  `PaperLib.ZeroHeckeAlgebra.finrank_eq_natCard`:
  defining relations, universal property, Demazure multiplication, and rank.
* `PaperLib.ZeroHeckeAlgebra.mul_comm_of_coxeterMatrixA_one`,
  `PaperLib.ZeroHeckeAlgebra.pi_zero_mul_pi_one_ne_of_coxeterMatrixA_two`,
  `PaperLib.ZeroHeckeAlgebra.exists_mul_ne_mul_coxeterMatrixA_two_int`:
  rank-one commutativity and rank-two noncommutativity witnesses.
* `PaperLib.ZeroHeckeAlgebra.mem_parabolic_iff`,
  `PaperLib.ZeroHeckeAlgebra.barPi_mul_self`, `PaperLib.ZeroHeckeAlgebra.hatPi_mul_self`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_hatPi`, `PaperLib.ZeroHeckeAlgebra.hatPi_mul_pi`,
  `PaperLib.ZeroHeckeAlgebra.prod_map_barPi_braidWord`,
  `PaperLib.ZeroHeckeAlgebra.prod_map_hatPi_braidWord`,
  `PaperLib.ZeroHeckeAlgebra.barPi_mul_barPiW_of_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.barPi_mul_barPiW_of_not_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.barPiW_mul_barPi_of_isRightDescent`,
  `PaperLib.ZeroHeckeAlgebra.barPiW_mul_barPi_of_not_isRightDescent`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_hatPiW_of_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.pi_mul_hatPiW_of_not_isLeftDescent`,
  `PaperLib.ZeroHeckeAlgebra.hatPiW_mul_pi_of_isRightDescent`,
  `PaperLib.ZeroHeckeAlgebra.hatPiW_mul_pi_of_not_isRightDescent`,
  `PaperLib.ZeroHeckeAlgebra.barPiW_eq_sum_bruhatIic`,
  `PaperLib.ZeroHeckeAlgebra.hatPiW_eq_sum_bruhatIic`,
  `PaperLib.ZeroHeckeAlgebra.piW_eq_sum_bruhatIic_barPiW`:
  parabolic support, dual generator rules, and Bruhat Möbius transitions.

## References

* P. N. Norton, *0-Hecke algebras*, J. Austral. Math. Soc. Ser. A **27** (1979), 337–357,
  doi:10.1017/s1446788700012453.
* R. W. Carter, *Representation theory of the 0-Hecke algebra*, J. Algebra **104** (1986),
  89–103, doi:10.1016/0021-8693(86)90238-3.
* D. Krob and J.-Y. Thibon, *Noncommutative symmetric functions IV: quantum linear groups and Hecke
  algebras at q = 0*, J. Algebraic Combin. **6** (1997), 339–376, doi:10.1023/a:1008673127310.
* M. Fayers, *0-Hecke algebras of finite Coxeter groups*, J. Pure Appl. Algebra **199** (2005),
  27–41, doi:10.1016/j.jpaa.2004.12.001.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, 2005, doi:10.1007/3-540-27596-7.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  Oxford University Press, 2000, doi:10.1093/oso/9780198502500.001.0001.

## Tags

zero-Hecke algebra, Demazure basis, complement involution, Bruhat order, parabolic subalgebra
-/

public section

namespace PaperLib

open scoped TensorProduct
open _root_.CoxeterSystem MulOpposite

/-- The **0-Hecke algebra** `ℋ₀(M, R) := R[H₀(M)]` of a Coxeter matrix `M` over `R`. -/
@[expose] def ZeroHeckeAlgebra {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommSemiring R] :
    Type _ := MonoidAlgebra R (ZeroHeckeMonoid M)

namespace ZeroHeckeAlgebra
section Instances
variable {B : Type*} {M : CoxeterMatrix B}
/-- Semiring structure on `ZeroHeckeAlgebra M R` over a commutative semiring `R`. -/
noncomputable instance instSemiring {R : Type*} [CommSemiring R] :
    Semiring (ZeroHeckeAlgebra M R) := inferInstanceAs (Semiring (MonoidAlgebra R _))

/-- Ring structure on `ZeroHeckeAlgebra M R` over a commutative ring `R`. -/
noncomputable instance instRing {R : Type*} [CommRing R] :
    Ring (ZeroHeckeAlgebra M R) := inferInstanceAs (Ring (MonoidAlgebra R _))

/-- Inhabited instance on `ZeroHeckeAlgebra M R`. -/
instance instInhabited {R : Type*} [CommSemiring R] :
    Inhabited (ZeroHeckeAlgebra M R) := inferInstanceAs (Inhabited (MonoidAlgebra R _))

/-- Algebra structure on `ZeroHeckeAlgebra M R` over any base commutative semiring `S` under `R`. -/
noncomputable instance (priority := 900) instAlgebra' {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra S R] : Algebra S (ZeroHeckeAlgebra M R) :=
  inferInstanceAs (Algebra S (MonoidAlgebra R _))

/-- Canonical `R`-algebra structure on `ZeroHeckeAlgebra M R`. -/
noncomputable instance instAlgebra {R : Type*} [CommSemiring R] :
    Algebra R (ZeroHeckeAlgebra M R) := inferInstance

/-- Scalar tower compatibility on `ZeroHeckeAlgebra M R`. -/
instance instIsScalarTower {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [SMul S T] [Algebra S R] [Algebra T R] [IsScalarTower S T R] :
    IsScalarTower S T (ZeroHeckeAlgebra M R) :=
  inferInstanceAs (IsScalarTower S T (MonoidAlgebra R _))

/-- Commuting scalar actions on `ZeroHeckeAlgebra M R`. -/
instance instSMulCommClass {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra S R] [Algebra T R] : SMulCommClass S T (ZeroHeckeAlgebra M R) :=
  inferInstanceAs (SMulCommClass S T (MonoidAlgebra R _))
end Instances
section Presentation
variable {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommSemiring R]
/-- Canonical monoid embedding `ZeroHeckeMonoid M →* ZeroHeckeAlgebra M R`. -/
noncomputable def ofMonoid : ZeroHeckeMonoid M →* ZeroHeckeAlgebra M R := MonoidAlgebra.of R _

/-- Definitional unfolding of `ofMonoid M R` as `MonoidAlgebra.of R (ZeroHeckeMonoid M)`. -/
theorem ofMonoid_def : ofMonoid M R = MonoidAlgebra.of R (ZeroHeckeMonoid M) := (rfl)

/-- `ofMonoid M R x` equals `MonoidAlgebra.single x 1`. -/
theorem ofMonoid_apply (x : ZeroHeckeMonoid M) : ofMonoid M R x = .single x 1 := (rfl)
variable {R}
/-- Positive idempotent generator `πᵢ := [τᵢ]` of `ZeroHeckeAlgebra M R` at `i : B`. -/
noncomputable def pi (i : B) : ZeroHeckeAlgebra M R := .single (.gen M i) 1

/-- Definitional unfolding of `pi M i` as `MonoidAlgebra.single (.gen M i) 1`. -/
theorem pi_def (i : B) : pi M (R := R) i = .single (.gen M i) 1 := (rfl)

variable (R) in
/-- Embedding the monoid generator `ZeroHeckeMonoid.gen M i` yields `pi M i`. -/
@[simp, grind =] theorem ofMonoid_gen (i : B) : ofMonoid M R (.gen M i) = pi M i := (rfl)

private lemma ofMonoid_prod_map_gen (ω : List B) :
    ofMonoid M R ((ω.map (ZeroHeckeMonoid.gen M)).prod) = (ω.map (pi M (R := R))).prod := by
  simpa only [List.map_map, Function.comp_def, ofMonoid_gen] using
    (ofMonoid M R).map_list_prod (ω.map (ZeroHeckeMonoid.gen M))

/-- Every positive generator `pi M i` is idempotent: `pi M i * pi M i = pi M i`. -/
@[simp, grind =] theorem pi_mul_self (i : B) : pi M (R := R) i * pi M i = pi M i := by
  rw [← ofMonoid_gen M R, ← map_mul, ZeroHeckeMonoid.gen_mul_self]

/-- `pi M i` is an idempotent element of `ZeroHeckeAlgebra M R`. -/
theorem isIdempotentElem_pi (i : B) : IsIdempotentElem (pi M (R := R) i) := pi_mul_self M i

/-- The generators `pi M i` satisfy the homogeneous Coxeter braid relations of `M`. -/
theorem prod_map_pi_braidWord (i j : B) :
    ((braidWord M i j).map (pi M (R := R))).prod = ((braidWord M j i).map (pi M)).prod := by
  rw [← ofMonoid_prod_map_gen, ← ofMonoid_prod_map_gen, ZeroHeckeMonoid.prod_map_gen_braidWord]
variable {M}
/-- Positive generators at Coxeter-matrix entry `M i j = 2` commute in `ZeroHeckeAlgebra M R`. -/
theorem pi_comm_of_eq_two {i j : B} (h : M i j = 2) :
    pi M (R := R) i * pi M j = pi M j * pi M i := by
  simpa only [map_mul, ofMonoid_gen] using
    congrArg (ofMonoid M R) (ZeroHeckeMonoid.gen_comm_of_eq_two h)

/-- Positive generators at Coxeter-matrix entry `M i j = 3` satisfy the length-3 braid relation. -/
theorem pi_braid_of_eq_three {i j : B} (h : M i j = 3) :
    pi M (R := R) i * pi M j * pi M i = pi M j * pi M i * pi M j := by
  simpa only [map_mul, ofMonoid_gen] using
    congrArg (ofMonoid M R) (ZeroHeckeMonoid.gen_braid_of_eq_three h)
end Presentation
section Lift
variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommSemiring R]
variable {A : Type*} [Semiring A] [Algebra R A]
variable (M) in
/-- Universal property of `ZeroHeckeAlgebra M R` for idempotent families obeying braid laws. -/
noncomputable def lift (f : B → A) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    ZeroHeckeAlgebra M R →ₐ[R] A :=
  MonoidAlgebra.lift R A (ZeroHeckeMonoid M) (ZeroHeckeMonoid.lift M f hidem hbraid)

variable (M) in
/-- Definitional unfolding of `lift M f hidem hbraid` via `MonoidAlgebra.lift`. -/
theorem lift_def (f : B → A) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    lift M f hidem hbraid =
      MonoidAlgebra.lift R A (ZeroHeckeMonoid M) (ZeroHeckeMonoid.lift M f hidem hbraid) := (rfl)

/-- `lift M f hidem hbraid` agrees with `ZeroHeckeMonoid.lift` on `ofMonoid M R x`. -/
@[simp, grind =] theorem lift_ofMonoid (f : B → A) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    (x : ZeroHeckeMonoid M) :
    lift M f hidem hbraid (ofMonoid M R x) = ZeroHeckeMonoid.lift M f hidem hbraid x :=
  MonoidAlgebra.lift_of _ x

/-- `lift M f hidem hbraid` sends the generator `pi M i` to `f i`. -/
@[simp, grind =] theorem lift_pi (f : B → A) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) (i : B) :
    lift M f hidem hbraid (pi M (R := R) i) = f i := by
  rw [← ofMonoid_gen M R, lift_ofMonoid, ZeroHeckeMonoid.lift_gen]

variable (M R) in
/-- The positive generators `{pi M i | i : B}` generate `ZeroHeckeAlgebra M R` as an `R`-algebra. -/
@[simp] theorem adjoin_range_pi : Algebra.adjoin R (Set.range (pi M (R := R))) = ⊤ := by
  rw [eq_top_iff]; rintro (x : MonoidAlgebra R (ZeroHeckeMonoid M)) -
  change (x : ZeroHeckeAlgebra M R) ∈ (Algebra.adjoin R (Set.range (pi M (R := R)))).toSubmodule
  rw [Algebra.adjoin_eq_span]
  have htop : ((Submonoid.closure (Set.range (pi M (R := R))) :
      Submonoid (ZeroHeckeAlgebra M R)) : Set (ZeroHeckeAlgebra M R)) =
      Set.range (ofMonoid M R) := by
    have hrange : Set.range (pi M (R := R)) =
        ofMonoid M R '' Set.range (ZeroHeckeMonoid.gen M) := by ext y; simp [← ofMonoid_gen]
    rw [hrange, ← MonoidHom.map_mclosure, ZeroHeckeMonoid.closure_range_gen]; ext y; simp
  rw [htop]
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | single m r =>
    have h1 : (MonoidAlgebra.single m (1 : R) : ZeroHeckeAlgebra M R) ∈
        Submodule.span R (Set.range (ofMonoid M R)) := Submodule.subset_span ⟨m, rfl⟩
    have hsmul : r • (MonoidAlgebra.single m (1 : R) : ZeroHeckeAlgebra M R) =
        (MonoidAlgebra.single m r : ZeroHeckeAlgebra M R) := by
      simpa only [mul_one] using MonoidAlgebra.smul_single' r m (1 : R)
    exact hsmul ▸ Submodule.smul_mem _ r h1

/-- Ring homomorphisms out of `ZeroHeckeAlgebra M R` are determined on scalars and `pi M`. -/
theorem ringHom_ext {D : Type*} [Semiring D] {F G : ZeroHeckeAlgebra M R →+* D}
    (hR : ∀ r : R, F (algebraMap R (ZeroHeckeAlgebra M R) r) =
      G (algebraMap R (ZeroHeckeAlgebra M R) r))
    (hpi : ∀ i : B, F (pi M i) = G (pi M i)) : F = G := by
  ext x; have hx : x ∈ Algebra.adjoin R (Set.range (pi M (R := R))) := by
    rw [adjoin_range_pi]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hpi i
  | algebraMap r => exact hR r
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ _ _ ha hb => simp only [map_mul, ha, hb]

/-- Two `R`-algebra homomorphisms out of `ZeroHeckeAlgebra M R` agreeing on `pi M` are equal. -/
@[ext high] theorem hom_ext {F G : ZeroHeckeAlgebra M R →ₐ[R] A}
    (h : ∀ i, F (pi M i) = G (pi M i)) : F = G :=
  AlgHom.toRingHom_injective (ringHom_ext (fun r ↦ F.commutes r ▸ (G.commutes r).symm) h)

variable (M) in
/-- Existence and uniqueness of the universal `R`-algebra lift out of `ZeroHeckeAlgebra M R`. -/
theorem existsUnique_lift (f : B → A) (hidem : ∀ i, f i * f i = f i)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    ∃! F : ZeroHeckeAlgebra M R →ₐ[R] A, ∀ i, F (pi M i) = f i :=
  ⟨lift M f hidem hbraid, lift_pi f hidem hbraid,
    fun _ hF ↦ hom_ext fun i ↦ (hF i).trans (lift_pi f hidem hbraid i).symm⟩
end Lift
section DemazureBasis
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommSemiring R]
/-- The **Demazure basis element** `π_w := [τ_w]` of `ZeroHeckeAlgebra M R` attached to `w : W`. -/
noncomputable def piW (w : W) : ZeroHeckeAlgebra M R := .single (.ofCoxeter cs w) 1

/-- Definitional unfolding of `piW cs w` as `MonoidAlgebra.single (.ofCoxeter cs w) 1`. -/
theorem piW_def (w : W) : piW (R := R) cs w = .single (.ofCoxeter cs w) 1 := (rfl)

/-- Embedding `ZeroHeckeMonoid.ofCoxeter cs w` via `ofMonoid M R` yields `piW cs w`. -/
@[simp, grind =] theorem ofMonoid_ofCoxeter (w : W) :
    ofMonoid M R (.ofCoxeter cs w) = piW cs w := (rfl)

/-- Along any reduced word `ω`, `piW cs (cs.wordProd ω)` is the product of `pi M` along `ω`. -/
theorem piW_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    piW (R := R) cs (cs.wordProd ω) = (ω.map (pi M)).prod := by
  rw [← ofMonoid_ofCoxeter, ZeroHeckeMonoid.ofCoxeter_wordProd cs hω, ofMonoid_prod_map_gen]

/-- The Demazure basis element at the identity `1 : W` equals `1`. -/
@[simp, grind =] theorem piW_one : piW (R := R) cs 1 = 1 :=
  (congrArg (ofMonoid M R) (ZeroHeckeMonoid.ofCoxeter_one cs)).trans (map_one _)

/-- The Demazure basis element at the simple reflection `cs.simple i` equals `pi M i`. -/
@[simp, grind =] theorem piW_simple (i : B) : piW (R := R) cs (cs.simple i) = pi M i :=
  congrArg (ofMonoid M R) (ZeroHeckeMonoid.ofCoxeter_simple cs i)

/-- For every word `ω : List B`, `piW cs (cs.demazureProd ω)` equals `(ω.map (pi M)).prod`. -/
theorem piW_demazureProd (ω : List B) :
    piW (R := R) cs (cs.demazureProd ω) = (ω.map (pi M)).prod := by
  rw [← ofMonoid_ofCoxeter, ZeroHeckeMonoid.ofCoxeter_demazureProd, ofMonoid_prod_map_gen]

/-- Demazure multiplication law: `piW cs u * piW cs v = piW cs (cs.demazureMul u v)`. -/
@[simp, grind =] theorem piW_mul_piW (u v : W) :
    piW (R := R) cs u * piW cs v = piW cs (cs.demazureMul u v) := by
  rw [← ofMonoid_ofCoxeter, ← ofMonoid_ofCoxeter, ← map_mul,
    ← ZeroHeckeMonoid.ofCoxeter_demazureMul, ofMonoid_ofCoxeter]

/-- When lengths add (`ℓ(u * v) = ℓ(u) + ℓ(v)`), `piW cs u * piW cs v = piW cs (u * v)`. -/
theorem piW_mul_piW_of_length_add {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    piW (R := R) cs u * piW cs v = piW cs (u * v) := by
  rw [piW_mul_piW, CoxeterSystem.demazureMul_eq_mul_of_length_add cs h]

/-- Left multiplication by `pi M i` at a left descent absorbs: `pi M i * piW cs w = piW cs w`. -/
@[simp, grind =] theorem pi_mul_piW_of_isLeftDescent {w : W} {i : B}
    (h : cs.IsLeftDescent w i) : pi M (R := R) i * piW cs w = piW cs w := by
  rw [← piW_simple cs, piW_mul_piW, cs.simple_demazureMul, cs.demazureLeftStep_of_isLeftDescent h]

/-- Left multiplication by `pi M i` at a left ascent: `pi M i * piW cs w = piW cs (sᵢ * w)`. -/
@[simp, grind =] theorem pi_mul_piW_of_not_isLeftDescent {w : W} {i : B}
    (h : ¬ cs.IsLeftDescent w i) : pi M (R := R) i * piW cs w = piW cs (cs.simple i * w) := by
  rw [← piW_simple cs, piW_mul_piW, cs.simple_demazureMul,
    cs.demazureLeftStep_of_not_isLeftDescent h]

/-- Right multiplication by `pi M i` at a right descent absorbs: `piW cs w * pi M i = piW cs w`. -/
@[simp, grind =] theorem piW_mul_pi_of_isRightDescent {w : W} {i : B}
    (h : cs.IsRightDescent w i) : piW (R := R) cs w * pi M i = piW cs w := by
  rw [← piW_simple cs, piW_mul_piW, cs.demazureMul_simple,
    cs.demazureRightStep_of_isRightDescent h]

/-- Right multiplication by `pi M i` at a right ascent: `piW cs w * pi M i = piW cs (w * sᵢ)`. -/
@[simp, grind =] theorem piW_mul_pi_of_not_isRightDescent {w : W} {i : B}
    (h : ¬ cs.IsRightDescent w i) : piW (R := R) cs w * pi M i = piW cs (w * cs.simple i) := by
  rw [← piW_simple cs, piW_mul_piW, cs.demazureMul_simple,
    cs.demazureRightStep_of_not_isRightDescent h]

private noncomputable def toCoxeterEquiv : ZeroHeckeMonoid M ≃ W :=
  (Equiv.ofBijective (ZeroHeckeMonoid.ofCoxeter cs) (ZeroHeckeMonoid.ofCoxeter_bijective cs)).symm

private lemma toCoxeterEquiv_symm_apply (w : W) :
    (toCoxeterEquiv cs).symm w = ZeroHeckeMonoid.ofCoxeter cs w := (rfl)

/-- Free `R`-module Demazure basis `{piW cs w | w : W}` of `ZeroHeckeAlgebra M R`. -/
noncomputable def basisPiW : Module.Basis W R (ZeroHeckeAlgebra M R) :=
  (MonoidAlgebra.basis (ZeroHeckeMonoid M) R).reindex (toCoxeterEquiv cs)

/-- Coercion of `basisPiW cs` to a function `W → ZeroHeckeAlgebra M R` equals `piW cs`. -/
@[simp, grind =] theorem coe_basisPiW : ⇑(basisPiW (R := R) cs) = piW (R := R) cs := by
  ext w
  change ((MonoidAlgebra.basis (ZeroHeckeMonoid M) R).reindex (toCoxeterEquiv cs)) w =
    MonoidAlgebra.single (ZeroHeckeMonoid.ofCoxeter cs w) 1
  rw [Module.Basis.reindex_apply, toCoxeterEquiv_symm_apply, MonoidAlgebra.basis_apply]

/-- The family `piW cs : W → ZeroHeckeAlgebra M R` is `R`-linearly independent. -/
theorem linearIndependent_piW : LinearIndependent R (piW (R := R) cs) :=
  coe_basisPiW (R := R) cs ▸ (basisPiW cs).linearIndependent

/-- The family `piW cs : W → ZeroHeckeAlgebra M R` spans `ZeroHeckeAlgebra M R` over `R`. -/
@[simp] theorem span_range_piW : Submodule.span R (Set.range (piW (R := R) cs)) = ⊤ :=
  coe_basisPiW (R := R) cs ▸ (basisPiW cs).span_eq

/-- Over a nontrivial commutative semiring `R`, `piW cs : W → ZeroHeckeAlgebra M R` is injective. -/
theorem piW_injective [Nontrivial R] : Function.Injective (piW (R := R) cs) :=
  coe_basisPiW (R := R) cs ▸ (basisPiW (R := R) cs).injective

/-- `ZeroHeckeAlgebra M R` is a free `R`-module. -/
instance instModuleFree : Module.Free R (ZeroHeckeAlgebra M R) :=
  .of_basis (basisPiW (R := R) M.toCoxeterSystem)

variable (M R) in
/-- `algebraMap R (ZeroHeckeAlgebra M R)` is injective for every Coxeter matrix `M`. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (ZeroHeckeAlgebra M R)) := by
  intro r₁ r₂ h
  have h1 := congrArg (fun x ↦ (basisPiW (R := R) M.toCoxeterSystem).repr x 1) h
  simpa only [Algebra.algebraMap_eq_smul_one, ← piW_one M.toCoxeterSystem, ← coe_basisPiW,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] using h1

/-- Over a nontrivial commutative semiring `R`, `ZeroHeckeAlgebra M R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (ZeroHeckeAlgebra M R) :=
  (algebraMap_injective M R).nontrivial

include cs in
/-- When `W` is finite, `ZeroHeckeAlgebra M R` is a finite `R`-module. -/
theorem moduleFinite_of_finite [Finite W] : Module.Finite R (ZeroHeckeAlgebra M R) := by
  let _ := Fintype.ofFinite W; exact Module.Finite.of_basis (basisPiW (R := R) cs)

include cs in
/-- Over `R` with `StrongRankCondition`, `Module.finrank R (ZeroHeckeAlgebra M R) = Nat.card W`. -/
theorem finrank_eq_natCard [StrongRankCondition R] :
    Module.finrank R (ZeroHeckeAlgebra M R) = Nat.card W :=
  Module.finrank_eq_nat_card_basis (basisPiW (R := R) cs)
end DemazureBasis
section SeparationWitnesses
/-- In rank `1` (`CoxeterMatrix.A 1`), `ZeroHeckeAlgebra (CoxeterMatrix.A 1) R` is commutative. -/
theorem mul_comm_of_coxeterMatrixA_one {R : Type*} [CommSemiring R]
    (x y : ZeroHeckeAlgebra (CoxeterMatrix.A 1) R) : x * y = y * x := by
  have hmem (z : ZeroHeckeAlgebra (CoxeterMatrix.A 1) R) :
      z ∈ Algebra.adjoin R (Set.range (pi (CoxeterMatrix.A 1) (R := R))) := by
    rw [adjoin_range_pi]; trivial
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem y) ?_).eq; rintro _ ⟨j, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem x) ?_).symm; rintro _ ⟨i, rfl⟩
  rw [Subsingleton.elim i j]

/-- In rank `2` (`CoxeterMatrix.A 2`), `pi 0` and `pi 1` do not commute when `[Nontrivial R]`. -/
theorem pi_zero_mul_pi_one_ne_of_coxeterMatrixA_two (R : Type*) [CommSemiring R] [Nontrivial R] :
    pi (CoxeterMatrix.A 2) (R := R) 0 * pi (CoxeterMatrix.A 2) 1 ≠
      pi (CoxeterMatrix.A 2) 1 * pi (CoxeterMatrix.A 2) 0 := by
  intro heq; let cs := TauCeti.permCoxeterSystem 3
  rw [← ofMonoid_gen _ R, ← ofMonoid_gen _ R, ← map_mul, ← map_mul] at heq
  obtain ⟨u, hu⟩ := ZeroHeckeMonoid.ofCoxeter_surjective cs (.gen _ 0 * .gen _ 1)
  obtain ⟨v, hv⟩ := ZeroHeckeMonoid.ofCoxeter_surjective cs (.gen _ 1 * .gen _ 0)
  rw [← hu, ← hv, ofMonoid_ofCoxeter, ofMonoid_ofCoxeter] at heq
  exact ZeroHeckeMonoid.coxeterMatrixA_two_structure.2.1
    (hu ▸ hv ▸ congrArg (ZeroHeckeMonoid.ofCoxeter cs) (piW_injective cs heq))

/-- Over `ℤ`, `ZeroHeckeAlgebra (CoxeterMatrix.A 2) ℤ` is noncommutative. -/
theorem exists_mul_ne_mul_coxeterMatrixA_two_int :
    ∃ x y : ZeroHeckeAlgebra (CoxeterMatrix.A 2) ℤ, x * y ≠ y * x :=
  ⟨_, _, pi_zero_mul_pi_one_ne_of_coxeterMatrixA_two ℤ⟩
end SeparationWitnesses
section Reversal
variable {B : Type*} (M : CoxeterMatrix B) (R : Type*) [CommSemiring R]
private noncomputable def reverseOpHom :
    ZeroHeckeAlgebra M R →ₐ[R] (ZeroHeckeAlgebra M R)ᵐᵒᵖ :=
  MonoidAlgebra.lift R (ZeroHeckeAlgebra M R)ᵐᵒᵖ (ZeroHeckeMonoid M)
    ((ofMonoid M R).op.comp (ZeroHeckeMonoid.reverseOp M).toMonoidHom)

private lemma reverseOpHom_ofMonoid (x : ZeroHeckeMonoid M) :
    reverseOpHom M R (ofMonoid M R x) = op (ofMonoid M R (ZeroHeckeMonoid.reverse M x)) := by
  rw [ZeroHeckeMonoid.reverse_def]; exact MonoidAlgebra.lift_of _ x

private lemma reverseOpHom_pi (i : B) : reverseOpHom M R (pi M i) = op (pi M i) := by
  rw [← ofMonoid_gen M R, reverseOpHom_ofMonoid, ZeroHeckeMonoid.reverse_gen]

/-- Involutive word-reversal isomorphism `ZeroHeckeAlgebra M R ≃ₐ[R] (ZeroHeckeAlgebra M R)ᵐᵒᵖ`. -/
noncomputable def reverseOp : ZeroHeckeAlgebra M R ≃ₐ[R] (ZeroHeckeAlgebra M R)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (reverseOpHom M R) (AlgHom.opComm (reverseOpHom M R))
    (AlgHom.ext fun y ↦ unop_injective <| DFunLike.congr_fun
      (hom_ext (F := (AlgHom.opComm (reverseOpHom M R)).comp (reverseOpHom M R))
        (G := AlgHom.id R _) fun i ↦ by simp [AlgHom.opComm, reverseOpHom_pi]) (unop y))
    (hom_ext fun i ↦ by simp [AlgHom.opComm, reverseOpHom_pi])

/-- The `R`-linear word-reversal anti-involution on `ZeroHeckeAlgebra M R`. -/
noncomputable def reverse : ZeroHeckeAlgebra M R →ₗ[R] ZeroHeckeAlgebra M R :=
  (opLinearEquiv R).symm.toLinearMap ∘ₗ (reverseOp M R).toLinearMap

/-- Definitional unfolding of `reverse M R` via `(opLinearEquiv R).symm` and `reverseOp M R`. -/
theorem reverse_def :
    reverse M R = (opLinearEquiv R).symm.toLinearMap ∘ₗ (reverseOp M R).toLinearMap := (rfl)
variable {M R}
/-- `reverseOp M R` sends every positive generator `pi M i` to `op (pi M i)`. -/
@[simp, grind =] theorem reverseOp_pi (i : B) : reverseOp M R (pi M i) = op (pi M i) :=
  reverseOpHom_pi M R i

/-- Applying `MulOpposite.unop` to `reverseOp M R x` yields `reverse M R x`. -/
@[simp, grind =] theorem unop_reverseOp (x : ZeroHeckeAlgebra M R) :
    unop (reverseOp M R x) = reverse M R x := (rfl)

/-- Applying `MulOpposite.op` to `reverse M R x` yields `reverseOp M R x`. -/
@[simp, grind =] theorem op_reverse (x : ZeroHeckeAlgebra M R) :
    op (reverse M R x) = reverseOp M R x := (rfl)

/-- The inverse of `reverseOp M R` applies `reverse M R` after `MulOpposite.unop`. -/
@[simp, grind =] theorem reverseOp_symm_apply (y : (ZeroHeckeAlgebra M R)ᵐᵒᵖ) :
    (reverseOp M R).symm y = reverse M R (unop y) := (rfl)

/-- `reverse M R` fixes every positive generator `pi M i`. -/
@[simp, grind =] theorem reverse_pi (i : B) : reverse M R (pi M i) = pi M i :=
  op_injective (reverseOp_pi i)

/-- `reverse M R` fixes the multiplicative identity `1`. -/
@[simp, grind =] theorem reverse_one : reverse M R (1 : ZeroHeckeAlgebra M R) = 1 :=
  op_injective (map_one (reverseOp M R))

/-- `reverse M R` fixes every scalar `algebraMap R (ZeroHeckeAlgebra M R) r`. -/
@[simp, grind =] theorem reverse_algebraMap (r : R) :
    reverse M R (algebraMap R (ZeroHeckeAlgebra M R) r) = algebraMap R _ r :=
  op_injective ((reverseOp M R).commutes r)

/-- `reverse M R` reverses products: `reverse M R (x * y) = reverse M R y * reverse M R x`. -/
@[simp, grind =] theorem reverse_mul (x y : ZeroHeckeAlgebra M R) :
    reverse M R (x * y) = reverse M R y * reverse M R x :=
  op_injective (map_mul (reverseOp M R) x y)

/-- `reverse M R` is an involution: `reverse M R (reverse M R x) = x`. -/
@[simp, grind =] theorem reverse_reverse (x : ZeroHeckeAlgebra M R) :
    reverse M R (reverse M R x) = x :=
  congrArg unop ((reverseOp M R).apply_symm_apply (op x))

/-- On Demazure basis elements, `reverse M R` sends `piW cs w` to `piW cs w⁻¹`. -/
@[simp, grind =] theorem reverse_piW {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    reverse M R (piW cs w) = piW cs w⁻¹ := by
  change unop (reverseOpHom M R (ofMonoid M R (ZeroHeckeMonoid.ofCoxeter cs w))) = _
  rw [reverseOpHom_ofMonoid, unop_op, ZeroHeckeMonoid.reverse_ofCoxeter, ofMonoid_ofCoxeter]

/-- `reverseOp M R` sends the Demazure basis element `piW cs w` to `op (piW cs w⁻¹)`. -/
@[simp, grind =] theorem reverseOp_piW {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    reverseOp M R (piW cs w) = op (piW cs w⁻¹) := by rw [← op_reverse, reverse_piW]
end Reversal
section BaseChange
variable {B : Type*} (M : CoxeterMatrix B)
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
/-- Functoriality of `ZeroHeckeAlgebra` along a ring homomorphism `f : R →+* S`. -/
noncomputable def ringMap (f : R →+* S) : ZeroHeckeAlgebra M R →+* ZeroHeckeAlgebra M S :=
  MonoidAlgebra.mapRingHom (ZeroHeckeMonoid M) f

/-- `ringMap M f` sends the generator `pi M i` to `pi M i`. -/
@[simp, grind =] theorem ringMap_pi (f : R →+* S) (i : B) : ringMap M f (pi M i) = pi M i :=
  (MonoidAlgebra.mapRingHom_single f (ZeroHeckeMonoid.gen M i) 1).trans (by rw [map_one]; rfl)

/-- `ringMap M f` intertwines `algebraMap` with `f : R →+* S`. -/
@[simp, grind =] theorem ringMap_algebraMap (f : R →+* S) (r : R) :
    ringMap M f (algebraMap R (ZeroHeckeAlgebra M R) r) =
      algebraMap S (ZeroHeckeAlgebra M S) (f r) :=
  RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap (M := ZeroHeckeMonoid M) f) r

/-- `ringMap M f` sends each Demazure basis element `piW cs w` to `piW cs w`. -/
@[simp, grind =] theorem ringMap_piW {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (f : R →+* S) (w : W) : ringMap M f (piW cs w) = piW cs w :=
  (MonoidAlgebra.mapRingHom_single f (ZeroHeckeMonoid.ofCoxeter cs w) 1).trans
    (by rw [map_one]; rfl)

/-- `ringMap M` sends the identity ring homomorphism on `R` to the identity homomorphism. -/
@[simp] theorem ringMap_id : ringMap M (RingHom.id R) = RingHom.id (ZeroHeckeAlgebra M R) :=
  MonoidAlgebra.mapRingHom_id

/-- `ringMap M` is functorial with respect to composition of ring homomorphisms. -/
@[simp] theorem ringMap_comp {T : Type*} [CommSemiring T] (f : R →+* S) (g : S →+* T) :
    (ringMap M g).comp (ringMap M f) = ringMap M (g.comp f) :=
  (MonoidAlgebra.mapRingHom_comp g f).symm

section AlgebraBaseChange
variable (R S) [Algebra R S]
/-- Scalar-extension `R`-algebra homomorphism `ZeroHeckeAlgebra M R →ₐ[R] ZeroHeckeAlgebra M S`. -/
noncomputable def map : ZeroHeckeAlgebra M R →ₐ[R] ZeroHeckeAlgebra M S :=
  MonoidAlgebra.mapAlgHom (ZeroHeckeMonoid M) (Algebra.ofId R S)

/-- Definitional unfolding of `map M R S` via `MonoidAlgebra.mapAlgHom`. -/
theorem map_def :
    map M R S = MonoidAlgebra.mapAlgHom (ZeroHeckeMonoid M) (Algebra.ofId R S) := (rfl)

/-- `map M R S` sends the generator `pi M i` to `pi M i`. -/
@[simp, grind =] theorem map_pi (i : B) : map M R S (pi M i) = pi M i :=
  (MonoidAlgebra.mapAlgHom_single (Algebra.ofId R S) (ZeroHeckeMonoid.gen M i) 1).trans
    (by rw [map_one]; rfl)

/-- `map M R S` sends each Demazure basis element `piW cs w` to `piW cs w`. -/
@[simp, grind =] theorem map_piW {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    map M R S (piW cs w) = piW cs w :=
  (MonoidAlgebra.mapAlgHom_single (Algebra.ofId R S) (ZeroHeckeMonoid.ofCoxeter cs w) 1).trans
    (by rw [map_one]; rfl)

/-- `map M R R` is the identity `R`-algebra homomorphism on `ZeroHeckeAlgebra M R`. -/
@[simp] theorem map_id : map M R R = AlgHom.id R (ZeroHeckeAlgebra M R) := hom_ext fun i ↦ by simp

/-- Scalar extension `map M` is functorial along a scalar tower `R → S → T`. -/
@[simp] theorem map_comp (T : Type*) [CommSemiring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] :
    ((map M S T).restrictScalars R).comp (map M R S) = map M R T := hom_ext fun i ↦ by simp

private noncomputable def ofBaseChange :
    S ⊗[R] ZeroHeckeAlgebra M R →ₐ[S] ZeroHeckeAlgebra M S :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (map M R S) fun s _ ↦ by
    rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _

private lemma ofBaseChange_tmul (s : S) (x : ZeroHeckeAlgebra M R) :
    ofBaseChange M R S (s ⊗ₜ x) = s • map M R S x := by
  rw [ofBaseChange, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]

private noncomputable def toBaseChange :
    ZeroHeckeAlgebra M S →ₐ[S] S ⊗[R] ZeroHeckeAlgebra M R :=
  lift M (fun i ↦ 1 ⊗ₜ[R] pi M i)
    (fun i ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pi_mul_self])
    fun i j ↦ by
      have hprod (ω : List B) :
          (ω.map fun k ↦ (1 : S) ⊗ₜ[R] pi M (R := R) k).prod = 1 ⊗ₜ[R] (ω.map (pi M)).prod := by
        induction ω with
        | nil => rfl
        | cons k ω ih =>
          rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hprod, hprod, prod_map_pi_braidWord]

private lemma toBaseChange_pi (i : B) : toBaseChange M R S (pi M i) = 1 ⊗ₜ[R] pi M i :=
  lift_pi _ _ _ i

/-- Scalar base-change isomorphism `S ⊗[R] ZeroHeckeAlgebra M R ≃ₐ[S] ZeroHeckeAlgebra M S`. -/
noncomputable def baseChangeAlgEquiv :
    S ⊗[R] ZeroHeckeAlgebra M R ≃ₐ[S] ZeroHeckeAlgebra M S :=
  AlgEquiv.ofAlgHom (ofBaseChange M R S) (toBaseChange M R S)
    (hom_ext fun i ↦ by simp [toBaseChange_pi, ofBaseChange_tmul])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      (hom_ext fun i ↦ by simp [toBaseChange_pi, ofBaseChange_tmul]))

/-- `baseChangeAlgEquiv M R S` sends a pure tensor `s ⊗ₜ x` to `s • map M R S x`. -/
@[simp, grind =] theorem baseChangeAlgEquiv_tmul (s : S) (x : ZeroHeckeAlgebra M R) :
    baseChangeAlgEquiv M R S (s ⊗ₜ x) = s • map M R S x := ofBaseChange_tmul M R S s x

/-- `baseChangeAlgEquiv M R S` sends `1 ⊗ₜ piW cs w` to `piW cs w`. -/
@[grind =] theorem baseChangeAlgEquiv_one_tmul_piW {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (w : W) :
    baseChangeAlgEquiv M R S ((1 : S) ⊗ₜ[R] piW cs w) = piW cs w := by simp

/-- `(baseChangeAlgEquiv M R S).symm` sends `pi M i` to `1 ⊗ₜ[R] pi M i`. -/
@[simp, grind =] theorem baseChangeAlgEquiv_symm_pi (i : B) :
    (baseChangeAlgEquiv M R S).symm (pi M i) = 1 ⊗ₜ[R] pi M i := toBaseChange_pi M R S i

/-- `(baseChangeAlgEquiv M R S).symm` sends `piW cs w` to `1 ⊗ₜ[R] piW cs w`. -/
@[simp, grind =] theorem baseChangeAlgEquiv_symm_piW {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (w : W) :
    (baseChangeAlgEquiv M R S).symm (piW cs w) = 1 ⊗ₜ[R] piW cs w :=
  (baseChangeAlgEquiv M R S).injective (by simp)
end AlgebraBaseChange
end BaseChange
section Parabolic
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {R : Type*} [CommSemiring R]
variable (M R) in
/-- Standard parabolic 0-Hecke subalgebra `ℋ_{0, J}(M, R)` generated by `{pi M j | j ∈ J}`. -/
noncomputable def parabolic (J : Set B) : Subalgebra R (ZeroHeckeAlgebra M R) :=
  Algebra.adjoin R (pi M (R := R) '' J)

variable (M R) in
/-- Definitional unfolding of `parabolic M R J` as `Algebra.adjoin R (pi M '' J)`. -/
theorem parabolic_def (J : Set B) :
    parabolic M R J = Algebra.adjoin R (pi M (R := R) '' J) := (rfl)

/-- Every generator `pi M j` with `j ∈ J` lies in `parabolic M R J`. -/
theorem pi_mem_parabolic {J : Set B} {j : B} (hj : j ∈ J) :
    pi M (R := R) j ∈ parabolic M R J := Algebra.subset_adjoin ⟨j, hj, rfl⟩

/-- Inclusion of index sets induces inclusion of standard parabolic 0-Hecke subalgebras. -/
theorem parabolic_mono {I J : Set B} (h : I ⊆ J) : parabolic M R I ≤ parabolic M R J :=
  Algebra.adjoin_mono (Set.image_mono h)

variable (M R) in
/-- The empty-index parabolic subalgebra `parabolic M R ∅` is the bottom subalgebra `⊥`. -/
@[simp] theorem parabolic_empty : parabolic M R ∅ = ⊥ := by simp [parabolic]

variable (M R) in
/-- The full-index parabolic subalgebra `parabolic M R Set.univ` is the top subalgebra `⊤`. -/
@[simp] theorem parabolic_univ : parabolic M R Set.univ = ⊤ := by
  rw [parabolic, Set.image_univ, adjoin_range_pi]

private lemma toSubmodule_parabolic_eq_span_piW (cs : CoxeterSystem M W) (J : Set B) :
    (parabolic M R J).toSubmodule =
      Submodule.span R (piW (R := R) cs '' (cs.parabolic J : Set W)) := by
  rw [parabolic_def, Algebra.adjoin_eq_span]
  have himg : pi M (R := R) '' J = ofMonoid M R '' (ZeroHeckeMonoid.gen M '' J) := by
    ext x; simp [← ofMonoid_gen]
  rw [himg, ← MonoidHom.map_mclosure, ← ZeroHeckeMonoid.parabolic_def]
  have hset : ((ZeroHeckeMonoid.parabolic M J).map (ofMonoid M R) : Set (ZeroHeckeAlgebra M R)) =
      piW (R := R) cs '' (cs.parabolic J : Set W) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, rfl⟩; obtain ⟨w, rfl⟩ := ZeroHeckeMonoid.ofCoxeter_surjective cs m
      exact ⟨w, (ZeroHeckeMonoid.ofCoxeter_mem_parabolic_iff cs).mp hm, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, (ZeroHeckeMonoid.ofCoxeter_mem_parabolic_iff cs).mpr hw, rfl⟩
  rw [hset]

/-- Support characterization of `parabolic M R J` via `basisPiW cs` coordinates. -/
theorem mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {x : ZeroHeckeAlgebra M R} :
    x ∈ parabolic M R J ↔ ∀ w, (basisPiW cs).repr x w ≠ 0 → w ∈ cs.parabolic J := by
  change x ∈ (parabolic M R J).toSubmodule ↔ _
  rw [toSubmodule_parabolic_eq_span_piW cs J, ← coe_basisPiW cs, (basisPiW cs).mem_span_image]
  simp [Set.subset_def]

/-- For `w ∈ cs.parabolic J`, `piW cs w` belongs to `parabolic M R J`. -/
theorem piW_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    piW (R := R) cs w ∈ parabolic M R J := by
  change piW (R := R) cs w ∈ (parabolic M R J).toSubmodule
  rw [toSubmodule_parabolic_eq_span_piW cs J]; exact Submodule.subset_span ⟨w, hw, rfl⟩

/-- Over a nontrivial commutative semiring, `piW cs w ∈ parabolic M R J ↔ w ∈ cs.parabolic J`. -/
@[simp, grind =] theorem piW_mem_parabolic_iff [Nontrivial R] (cs : CoxeterSystem M W) {J : Set B}
    {w : W} : piW (R := R) cs w ∈ parabolic M R J ↔ w ∈ cs.parabolic J := by
  change piW (R := R) cs w ∈ (parabolic M R J).toSubmodule ↔ _
  rw [toSubmodule_parabolic_eq_span_piW cs J, ← coe_basisPiW cs]
  exact (basisPiW cs).self_mem_span_image

/-- Free `R`-basis of `parabolic M R J` indexed by `cs.parabolic J`. -/
noncomputable def parabolicBasis (cs : CoxeterSystem M W) (J : Set B) :
    Module.Basis (cs.parabolic J) R (parabolic M R J) := by
  have hli : LinearIndependent R (fun w : cs.parabolic J ↦ piW (R := R) cs w.val) :=
    (linearIndependent_piW (R := R) cs).comp Subtype.val Subtype.val_injective
  have hsub : Submodule.span R (Set.range fun w : cs.parabolic J ↦ piW (R := R) cs w.val) =
      (parabolic M R J).toSubmodule := by
    have hrange : Set.range (fun w : cs.parabolic J ↦ piW (R := R) cs w.val) =
        piW (R := R) cs '' (cs.parabolic J : Set W) := by ext x; simp
    rw [hrange, toSubmodule_parabolic_eq_span_piW cs J]
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsub)

/-- The `w`-th basis element of `parabolicBasis cs J` coerces to `piW cs w.1`. -/
@[simp, grind =] theorem coe_parabolicBasis_apply (cs : CoxeterSystem M W) (J : Set B)
    (w : cs.parabolic J) :
    ((parabolicBasis (R := R) cs J w : parabolic M R J) : ZeroHeckeAlgebra M R) = piW cs w.val := by
  rw [parabolicBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]

private lemma map_val_alternatingWord {J : Set B} (i j : J) (m : ℕ) :
    (alternatingWord i j m).map Subtype.val = alternatingWord i.val j.val m := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    rw [alternatingWord_succ, alternatingWord_succ, List.concat_eq_append, List.concat_eq_append,
      List.map_append, ih, List.map_singleton]

variable (M R) in
private noncomputable def toParabolicAlgHom (J : Set B) :
    ZeroHeckeAlgebra (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective) R →ₐ[R]
      parabolic M R J :=
  lift (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective)
    (fun j : J ↦ ⟨pi M (R := R) j.val, pi_mem_parabolic j.property⟩)
    (fun j ↦ Subtype.ext (pi_mul_self M j.val))
    fun i j ↦ Subtype.ext <| by
      have hcoe (ω : List J) :
          (((ω.map fun k : J ↦
              (⟨pi M (R := R) k.val, pi_mem_parabolic k.property⟩ : parabolic M R J)).prod :
            parabolic M R J) : ZeroHeckeAlgebra M R) =
            ((ω.map Subtype.val).map (pi M (R := R))).prod := by
        induction ω with
        | nil => rfl
        | cons k ω ih =>
          rw [List.map_cons, List.prod_cons, MulMemClass.coe_mul, ih, List.map_cons,
            List.map_cons, List.prod_cons]
      rw [hcoe, hcoe]
      simpa only [braidWord, CoxeterMatrix.comap_apply, map_val_alternatingWord] using
        prod_map_pi_braidWord M (R := R) i.val j.val

private lemma coe_toParabolicAlgHom_pi (J : Set B) (j : J) :
    (toParabolicAlgHom M R J (pi _ j) : ZeroHeckeAlgebra M R) = pi M j.val :=
  congrArg Subtype.val (lift_pi _ _ _ j)

private lemma coe_toParabolicAlgHom_piW (cs : CoxeterSystem M W) (J : Set B)
    (w : cs.parabolic J) :
    (toParabolicAlgHom M R J (piW (cs.parabolicSystem J) w) : ZeroHeckeAlgebra M R) =
      piW cs w.val := by
  obtain ⟨ω, hω, rfl⟩ := (cs.parabolicSystem J).exists_isReduced w
  rw [piW_wordProd _ hω, cs.parabolicSystem_wordProd,
    piW_wordProd cs ((cs.parabolicSystem_isReduced_iff J ω).mp hω)]
  change ((parabolic M R J).val.comp (toParabolicAlgHom M R J)) _ = _
  have hfn : ⇑((parabolic M R J).val.comp (toParabolicAlgHom M R J)) ∘ pi _ (R := R) =
      pi M (R := R) ∘ Subtype.val := funext (coe_toParabolicAlgHom_pi J)
  rw [map_list_prod, List.map_map, List.map_map, hfn]

private lemma toParabolicAlgHom_bijective (J : Set B) :
    Function.Bijective (toParabolicAlgHom M R J) := by
  let cs := M.toCoxeterSystem
  let b₁ := basisPiW (R := R) (cs.parabolicSystem J)
  let e := b₁.equiv (parabolicBasis cs J) (.refl _)
  have he : (toParabolicAlgHom M R J).toLinearMap = e.toLinearMap :=
    b₁.ext fun w ↦ Subtype.ext <| by
    change (toParabolicAlgHom M R J (b₁ w) : ZeroHeckeAlgebra M R) = (e (b₁ w) : _)
    rw [b₁.equiv_apply, Equiv.refl_apply, coe_basisPiW, coe_parabolicBasis_apply,
      coe_toParabolicAlgHom_piW cs J w]
  exact congrArg DFunLike.coe he ▸ e.bijective

variable (M R) in
/-- Canonical `R`-algebra isomorphism `ZeroHeckeAlgebra (M|_J) R ≃ₐ[R] parabolic M R J`. -/
noncomputable def parabolicAlgEquiv (J : Set B) :
    ZeroHeckeAlgebra (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective) R ≃ₐ[R]
      parabolic M R J :=
  AlgEquiv.ofBijective (toParabolicAlgHom M R J) (toParabolicAlgHom_bijective J)

/-- `parabolicAlgEquiv M R J` sends each restricted generator `pi _ j` to `pi M j.1`. -/
@[simp, grind =] theorem coe_parabolicAlgEquiv_pi (J : Set B) (j : J) :
    (parabolicAlgEquiv M R J (pi _ j) : ZeroHeckeAlgebra M R) = pi M j.val :=
  coe_toParabolicAlgHom_pi J j

/-- `parabolicAlgEquiv M R J` sends `piW (cs.parabolicSystem J) w` to `piW cs w.1`. -/
@[simp, grind =] theorem coe_parabolicAlgEquiv_piW (cs : CoxeterSystem M W) (J : Set B)
    (w : cs.parabolic J) :
    (parabolicAlgEquiv M R J (piW (cs.parabolicSystem J) w) : ZeroHeckeAlgebra M R) =
        piW cs w.val :=
  coe_toParabolicAlgHom_piW cs J w

/-- `(parabolicAlgEquiv M R J).symm` sends `piW cs w.1` back to `piW (cs.parabolicSystem J) w`. -/
@[simp, grind =] theorem parabolicAlgEquiv_symm_piW (cs : CoxeterSystem M W) (J : Set B)
    (w : cs.parabolic J) :
    (parabolicAlgEquiv M R J).symm ⟨piW cs w.val, piW_mem_parabolic cs w.property⟩ =
      piW (cs.parabolicSystem J) w :=
  (parabolicAlgEquiv M R J).injective (Subtype.ext (by simp))
end Parabolic
end ZeroHeckeAlgebra
namespace CoxeterSystem
section BruhatIic
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- The finite principal lower interval `{u : W | cs.BruhatLE u w}` packaged as a `Finset W`. -/
noncomputable def bruhatIicFinset (w : W) : Finset W := (cs.finite_setOf_bruhatLE w).toFinset

/-- Definitional unfolding of `bruhatIicFinset cs w` as
`(cs.finite_setOf_bruhatLE w).toFinset`. -/
theorem bruhatIicFinset_def (w : W) :
    bruhatIicFinset cs w = (cs.finite_setOf_bruhatLE w).toFinset := (rfl)

/-- Membership in `bruhatIicFinset cs w` is equivalent to `cs.BruhatLE u w`. -/
@[simp, grind =] theorem mem_bruhatIicFinset {u w : W} :
    u ∈ bruhatIicFinset cs w ↔ cs.BruhatLE u w := by simp [bruhatIicFinset]

/-- Every element `w : W` belongs to `bruhatIicFinset cs w`. -/
theorem self_mem_bruhatIicFinset (w : W) : w ∈ bruhatIicFinset cs w :=
  (mem_bruhatIicFinset cs).mpr (cs.bruhatLE_refl w)

/-- The identity `1 : W` belongs to `bruhatIicFinset cs w` for every `w : W`. -/
theorem one_mem_bruhatIicFinset (w : W) : (1 : W) ∈ bruhatIicFinset cs w :=
  (mem_bruhatIicFinset cs).mpr (cs.one_bruhatLE w)

/-- The principal Bruhat lower interval `bruhatIicFinset cs 1` is the singleton `{1}`. -/
@[simp, grind =] theorem bruhatIicFinset_one : bruhatIicFinset cs 1 = {1} :=
  Finset.ext fun _ ↦ by simp [cs.bruhatLE_one_iff]
end BruhatIic
end CoxeterSystem
namespace ZeroHeckeAlgebra
section DualGeneratorsAndComplement
variable {B W : Type*} [Group W] (M : CoxeterMatrix B) {R : Type*} [CommRing R]
/-- The **negative generator** `π̄ᵢ := πᵢ - 1` of `ZeroHeckeAlgebra M R`. -/
noncomputable def barPi (i : B) : ZeroHeckeAlgebra M R := pi M i - 1

/-- Definitional unfolding of `barPi M i` as `pi M i - 1`. -/
theorem barPi_def (i : B) : barPi M (R := R) i = pi M i - 1 := (rfl)

/-- The **complementary idempotent generator** `π̂ᵢ := 1 - πᵢ = -π̄ᵢ` of `ZeroHeckeAlgebra M R`. -/
noncomputable def hatPi (i : B) : ZeroHeckeAlgebra M R := 1 - pi M i

/-- Definitional unfolding of `hatPi M i` as `1 - pi M i`. -/
theorem hatPi_def (i : B) : hatPi M (R := R) i = 1 - pi M i := (rfl)

/-- `hatPi M i` equals `-barPi M i`. -/
theorem hatPi_eq_neg_barPi (i : B) : hatPi M (R := R) i = -barPi M i := (neg_sub _ _).symm

/-- `barPi M i` equals `-hatPi M i`. -/
theorem barPi_eq_neg_hatPi (i : B) : barPi M (R := R) i = -hatPi M i := (neg_sub _ _).symm

/-- Complementary partition of unity: `pi M i + hatPi M i = 1`. -/
@[simp, grind =] theorem pi_add_hatPi (i : B) : pi M (R := R) i + hatPi M i = 1 :=
  add_sub_cancel _ _

/-- Complementary partition of unity: `hatPi M i + pi M i = 1`. -/
@[simp, grind =] theorem hatPi_add_pi (i : B) : hatPi M (R := R) i + pi M i = 1 :=
  sub_add_cancel _ _

/-- Quadratic relation `barPi M i * barPi M i = -barPi M i`. -/
@[simp, grind =] theorem barPi_mul_self (i : B) : barPi M (R := R) i * barPi M i = -barPi M i := by
  rw [barPi_def, sub_mul, mul_sub, mul_one, one_mul, pi_mul_self, neg_sub]; abel

/-- Every complementary generator `hatPi M i` satisfies `hatPi M i * hatPi M i = hatPi M i`. -/
@[simp, grind =] theorem hatPi_mul_self (i : B) : hatPi M (R := R) i * hatPi M i = hatPi M i := by
  rw [hatPi_eq_neg_barPi, neg_mul_neg, barPi_mul_self]

/-- `hatPi M i` is an idempotent element of `ZeroHeckeAlgebra M R`. -/
theorem isIdempotentElem_hatPi (i : B) : IsIdempotentElem (hatPi M (R := R) i) := hatPi_mul_self M i

/-- Orthogonality `pi M i * hatPi M i = 0`. -/
@[simp, grind =] theorem pi_mul_hatPi (i : B) : pi M (R := R) i * hatPi M i = 0 := by
  rw [hatPi_def, mul_sub, mul_one, pi_mul_self, sub_self]

/-- Orthogonality `hatPi M i * pi M i = 0`. -/
@[simp, grind =] theorem hatPi_mul_pi (i : B) : hatPi M (R := R) i * pi M i = 0 := by
  rw [hatPi_def, sub_mul, one_mul, pi_mul_self, sub_self]

private lemma prod_map_barPi_of_isReduced {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {ω : List B} (hω : cs.IsReduced ω) :
    (ω.map (barPi M (R := R))).prod =
      ∑ u ∈ CoxeterSystem.bruhatIicFinset cs (cs.wordProd ω),
        (-1 : R) ^ (cs.length (cs.wordProd ω) - cs.length u) • piW cs u := by
  classical
  induction ω with
  | nil => simp [cs.wordProd_nil, CoxeterSystem.bruhatIicFinset_one cs]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    set w' := cs.wordProd ω; set w := cs.wordProd (i :: ω)
    have hw_eq : w = cs.simple i * w' := cs.wordProd_cons i ω
    have hlen_w : cs.length w = cs.length w' + 1 := hω.eq.trans (congrArg (· + 1) hω'.eq.symm)
    rw [List.map_cons, List.prod_cons, ih hω', barPi_def, sub_mul, one_mul, Finset.mul_sum]
    have hterm (v : W) :
        pi M (R := R) i * ((-1 : R) ^ (cs.length w' - cs.length v) • piW cs v) =
          (-1 : R) ^ (cs.length w' - cs.length v) •
            (if cs.IsLeftDescent v i then piW cs v else piW cs (cs.simple i * v)) := by
      rw [mul_smul_comm]; split_ifs with hv
      · rw [pi_mul_piW_of_isLeftDescent cs hv]
      · rw [pi_mul_piW_of_not_isLeftDescent cs hv]
    simp_rw [hterm]; apply (basisPiW cs).repr.injective; ext u
    let eu : ZeroHeckeAlgebra M R →ₗ[R] R := (basisPiW cs).coord u
    have heu (z : ZeroHeckeAlgebra M R) : (basisPiW cs).repr z u = eu z :=
      (Module.Basis.coord_apply _ _ _).symm
    rw [heu, heu]; simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    have hrepr (x : W) : eu (piW cs x) = if x = u then 1 else 0 := by
      rw [← heu, ← congrFun (coe_basisPiW cs) x, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    have hrepr_ite (v : W) :
        eu (if cs.IsLeftDescent v i then piW cs v else piW cs (cs.simple i * v)) =
          if cs.IsLeftDescent v i then (if v = u then 1 else 0)
          else (if cs.simple i * v = u then 1 else 0) := by
      by_cases hv : cs.IsLeftDescent v i <;> simp only [hv, ↓reduceIte, hrepr]
    simp_rw [hrepr_ite, hrepr]
    have hrhs : (∑ x ∈ CoxeterSystem.bruhatIicFinset cs w,
        (-1 : R) ^ (cs.length w - cs.length x) * if x = u then 1 else 0) =
        if cs.BruhatLE u w then (-1 : R) ^ (cs.length w - cs.length u) else 0 := by simp
    have hlhs2 : (∑ x ∈ CoxeterSystem.bruhatIicFinset cs w',
        (-1 : R) ^ (cs.length w' - cs.length x) * if x = u then 1 else 0) =
        if cs.BruhatLE u w' then (-1 : R) ^ (cs.length w' - cs.length u) else 0 := by simp
    rw [hrhs, hlhs2]
    have hlhs1_term (v : W) :
        (-1 : R) ^ (cs.length w' - cs.length v) *
          (if cs.IsLeftDescent v i then if v = u then 1 else 0
           else if cs.simple i * v = u then 1 else 0) =
        (if v = u then
          (if cs.IsLeftDescent u i then (-1 : R) ^ (cs.length w' - cs.length u) else 0) else 0) +
        (if v = cs.simple i * u then
          (if ¬cs.IsLeftDescent (cs.simple i * u) i then
            (-1 : R) ^ (cs.length w' - cs.length (cs.simple i * u)) else 0) else 0) := by
      have hswap : cs.simple i * v = u ↔ v = cs.simple i * u :=
        ⟨fun hv ↦ by rw [← hv, cs.simple_mul_simple_cancel_left],
         fun hv ↦ by rw [hv, cs.simple_mul_simple_cancel_left]⟩
      have hne : v ≠ cs.simple i * v := fun h ↦ by
        have := congrArg cs.length h; have := cs.length_simple_mul v i; omega
      rw [hswap]
      by_cases hv : cs.IsLeftDescent v i <;> by_cases hvu : v = u <;>
        by_cases hvsu : v = cs.simple i * u <;> simp_all
    simp_rw [hlhs1_term, Finset.sum_add_distrib, Finset.sum_ite_eq',
      CoxeterSystem.mem_bruhatIicFinset cs]
    by_cases huw : cs.BruhatLE u w
    · by_cases hui : cs.IsLeftDescent u i
      · have hnd_su : ¬ cs.IsLeftDescent (cs.simple i * u) i :=
          cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hui
        have hsu_le_w' : cs.BruhatLE (cs.simple i * u) w' := by
          have hmul := huw.simple_mul_simple_mul_of_isLeftDescent hui
          rwa [hw_eq, cs.simple_mul_simple_cancel_left] at hmul
        have hlen_su := cs.isLeftDescent_iff.mp hui
        have hexp : cs.length w' - cs.length (cs.simple i * u) = cs.length w - cs.length u := by
          omega
        by_cases huw' : cs.BruhatLE u w' <;> simp [huw, hui, hnd_su, hsu_le_w', huw', hexp]
      · have hd_su : cs.IsLeftDescent (cs.simple i * u) i := by
          rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
          exact hui
        have huw' : cs.BruhatLE u w' := by
          have hmul := huw.bruhatLE_simple_mul hui
          rwa [hw_eq, cs.simple_mul_simple_cancel_left] at hmul
        have hle_len := huw'.length_le
        have hexp : cs.length w - cs.length u = (cs.length w' - cs.length u) + 1 := by omega
        simp [huw, hui, hd_su, huw', hexp, pow_succ]
    · have hnot_uw' : ¬ cs.BruhatLE u w' := fun h ↦ huw <| by
        rw [hw_eq]; exact h.tail (cs.bruhatStep_simple_mul i (by rw [← hw_eq, hlen_w]; omega))
      have hnot_su :
          ¬ (cs.BruhatLE (cs.simple i * u) w' ∧ ¬ cs.IsLeftDescent (cs.simple i * u) i) := by
        rintro ⟨hsu, _⟩
        have hmul := hsu.simple_mul_of_not_isLeftDescent i
          (by rw [cs.not_isLeftDescent_iff, ← hw_eq, hlen_w])
        rw [cs.simple_mul_simple_cancel_left, ← hw_eq] at hmul; exact huw hmul
      by_cases h1 : cs.BruhatLE (cs.simple i * u) w' <;>
        by_cases h2 : cs.IsLeftDescent (cs.simple i * u) i <;> simp_all

/-- The negative generators `barPi M i` satisfy the Coxeter braid relations of `M`. -/
theorem prod_map_barPi_braidWord (i j : B) :
    ((braidWord M i j).map (barPi M (R := R))).prod = ((braidWord M j i).map (barPi M)).prod := by
  let cs := M.toCoxeterSystem
  rw [prod_map_barPi_of_isReduced cs (cs.isReduced_braidWord i j),
    prod_map_barPi_of_isReduced cs (cs.isReduced_braidWord j i), cs.wordProd_braidWord_eq]

private lemma prod_map_hatPi_eq_sign_smul_prod_map_barPi (ω : List B) :
    (ω.map (hatPi M (R := R))).prod = (-1 : R) ^ ω.length • (ω.map (barPi M)).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
      ih, hatPi_eq_neg_barPi, pow_succ, mul_comm ((-1 : R) ^ ω.length) (-1), mul_smul,
      neg_one_smul, neg_mul, mul_smul_comm]

/-- The complementary idempotent generators `hatPi M i` satisfy the braid relations of `M`. -/
theorem prod_map_hatPi_braidWord (i j : B) :
    ((braidWord M i j).map (hatPi M (R := R))).prod = ((braidWord M j i).map (hatPi M)).prod := by
  have hlen : (braidWord M i j).length = (braidWord M j i).length := by
    simp [braidWord, M.symmetric i j]
  rw [prod_map_hatPi_eq_sign_smul_prod_map_barPi, prod_map_hatPi_eq_sign_smul_prod_map_barPi,
    hlen, prod_map_barPi_braidWord]
variable (R)
private noncomputable def complementHom : ZeroHeckeAlgebra M R →ₐ[R] ZeroHeckeAlgebra M R :=
  lift M (hatPi M (R := R)) (hatPi_mul_self M) (prod_map_hatPi_braidWord M)

private lemma complementHom_pi (i : B) : complementHom M R (pi M i) = hatPi M i := lift_pi _ _ _ i

private lemma complementHom_comp_self :
    (complementHom M R).comp (complementHom M R) = AlgHom.id R (ZeroHeckeAlgebra M R) :=
  hom_ext fun i ↦ by simp [complementHom_pi, hatPi_def, sub_sub_cancel]

/-- Involutive complement `R`-algebra automorphism `θ_R` sending `pi M i ↦ hatPi M i`. -/
noncomputable def complementEquiv : ZeroHeckeAlgebra M R ≃ₐ[R] ZeroHeckeAlgebra M R :=
  AlgEquiv.ofAlgHom (complementHom M R) (complementHom M R)
    (complementHom_comp_self M R) (complementHom_comp_self M R)
variable {M R}
/-- `complementEquiv M R` is its own inverse: `(complementEquiv M R).symm = complementEquiv M R`. -/
@[simp, grind =] theorem complementEquiv_symm :
    (complementEquiv M R).symm = complementEquiv M R := (rfl)

/-- `complementEquiv M R` is involutive on every element `x : ZeroHeckeAlgebra M R`. -/
@[simp, grind =] theorem complementEquiv_apply_complementEquiv (x : ZeroHeckeAlgebra M R) :
    complementEquiv M R (complementEquiv M R x) = x := (complementEquiv M R).symm_apply_apply x

/-- `complementEquiv M R` sends `pi M i` to `hatPi M i`. -/
@[simp, grind =] theorem complementEquiv_pi (i : B) :
    complementEquiv M R (pi M i) = hatPi M i := complementHom_pi M R i

/-- `complementEquiv M R` sends `hatPi M i` back to `pi M i`. -/
@[simp, grind =] theorem complementEquiv_hatPi (i : B) :
    complementEquiv M R (hatPi M i) = pi M i := by
  rw [← complementEquiv_pi, complementEquiv_apply_complementEquiv]

/-- `complementEquiv M R` sends `barPi M i` to `-pi M i`. -/
@[simp, grind =] theorem complementEquiv_barPi (i : B) :
    complementEquiv M R (barPi M i) = -pi M i := by
  rw [barPi_eq_neg_hatPi, map_neg, complementEquiv_hatPi]

/-- `reverse M R` fixes every complementary generator `hatPi M i`. -/
@[simp, grind =] theorem reverse_hatPi (i : B) : reverse M R (hatPi M i) = hatPi M i := by
  rw [hatPi_def, map_sub, reverse_one, reverse_pi]

/-- `reverse M R` fixes every negative generator `barPi M i`. -/
@[simp, grind =] theorem reverse_barPi (i : B) : reverse M R (barPi M i) = barPi M i := by
  rw [barPi_def, map_sub, reverse_pi, reverse_one]

/-- `complementEquiv M R` commutes with `reverseOp M R`. -/
theorem reverseOp_complementEquiv (x : ZeroHeckeAlgebra M R) :
    reverseOp M R (complementEquiv M R x) = (complementEquiv M R).op (reverseOp M R x) :=
  DFunLike.congr_fun
    (hom_ext (F := (reverseOp M R).toAlgHom.comp (complementEquiv M R).toAlgHom)
      (G := (complementEquiv M R).toAlgHom.op.comp (reverseOp M R).toAlgHom)
      fun i ↦ unop_injective (by simp)) x

/-- `complementEquiv M R` commutes with `reverse M R`. -/
theorem reverse_complementEquiv (x : ZeroHeckeAlgebra M R) :
    reverse M R (complementEquiv M R x) = complementEquiv M R (reverse M R x) :=
  congrArg unop (reverseOp_complementEquiv x)
end DualGeneratorsAndComplement
section DualBasesAndBruhatTransitions
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R]
/-- Complementary Demazure basis element `π̂_w := θ_R(π_w)` in `ZeroHeckeAlgebra M R`. -/
noncomputable def hatPiW (w : W) : ZeroHeckeAlgebra M R := complementEquiv M R (piW cs w)

/-- Definitional unfolding of `hatPiW cs w` as `complementEquiv M R (piW cs w)`. -/
theorem hatPiW_def (w : W) : hatPiW (R := R) cs w = complementEquiv M R (piW cs w) := (rfl)

/-- Negative Matsumoto basis element `π̄_w := (-1)^{ℓ(w)} • π̂_w` in `ZeroHeckeAlgebra M R`. -/
noncomputable def barPiW (w : W) : ZeroHeckeAlgebra M R := (-1 : R) ^ cs.length w • hatPiW cs w

/-- Definitional unfolding of `barPiW cs w` as `(-1 : R) ^ cs.length w • hatPiW cs w`. -/
theorem barPiW_def (w : W) : barPiW (R := R) cs w = (-1 : R) ^ cs.length w • hatPiW cs w := (rfl)

/-- `complementEquiv M R` sends `piW cs w` to `hatPiW cs w`. -/
@[simp, grind =] theorem complementEquiv_piW (w : W) :
    complementEquiv M R (piW cs w) = hatPiW cs w := (rfl)

/-- `complementEquiv M R` sends `hatPiW cs w` back to `piW cs w`. -/
@[simp, grind =] theorem complementEquiv_hatPiW (w : W) :
    complementEquiv M R (hatPiW cs w) = piW cs w :=
  complementEquiv_apply_complementEquiv (piW cs w)

/-- Sign relation `hatPiW cs w = (-1 : R) ^ cs.length w • barPiW cs w`. -/
theorem hatPiW_eq_sign_smul_barPiW (w : W) :
    hatPiW (R := R) cs w = (-1 : R) ^ cs.length w • barPiW cs w := by
  rw [barPiW_def, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- `complementEquiv M R` sends `barPiW cs w` to `(-1 : R) ^ cs.length w • piW cs w`. -/
@[simp, grind =] theorem complementEquiv_barPiW (w : W) :
    complementEquiv M R (barPiW cs w) = (-1 : R) ^ cs.length w • piW cs w := by simp [barPiW_def]

/-- For every word `ω : List B`, `hatPiW cs (cs.demazureProd ω) = (ω.map (hatPi M)).prod`. -/
theorem hatPiW_demazureProd (ω : List B) :
    hatPiW (R := R) cs (cs.demazureProd ω) = (ω.map (hatPi M)).prod := by
  have hcomp : ⇑(complementEquiv M R) ∘ pi M (R := R) = hatPi M := funext complementEquiv_pi
  rw [hatPiW_def, piW_demazureProd cs ω, map_list_prod, List.map_map, hcomp]

/-- Along any reduced word `ω`, `hatPiW cs (cs.wordProd ω)` equals `(ω.map (hatPi M)).prod`. -/
theorem hatPiW_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    hatPiW (R := R) cs (cs.wordProd ω) = (ω.map (hatPi M)).prod := by
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω, hatPiW_demazureProd]

/-- Along any reduced word `ω`, `barPiW cs (cs.wordProd ω)` equals `(ω.map (barPi M)).prod`. -/
theorem barPiW_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    barPiW (R := R) cs (cs.wordProd ω) = (ω.map (barPi M)).prod := by
  rw [barPiW_def, hatPiW_wordProd cs hω, prod_map_hatPi_eq_sign_smul_prod_map_barPi, hω.eq,
    smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The complementary Demazure basis element at the identity `1 : W` equals `1`. -/
@[simp, grind =] theorem hatPiW_one : hatPiW (R := R) cs 1 = 1 :=
  (congrArg (complementEquiv M R) (piW_one cs)).trans (map_one _)

/-- The negative Matsumoto basis element at the identity `1 : W` equals `1`. -/
@[simp, grind =] theorem barPiW_one : barPiW (R := R) cs 1 = 1 := by simp [barPiW_def]

/-- The complementary basis element at the simple reflection `cs.simple i` equals `hatPi M i`. -/
@[simp, grind =] theorem hatPiW_simple (i : B) : hatPiW (R := R) cs (cs.simple i) = hatPi M i :=
  (congrArg (complementEquiv M R) (piW_simple cs i)).trans (complementEquiv_pi i)

/-- The negative basis element at the simple reflection `cs.simple i` equals `barPi M i`. -/
@[simp, grind =] theorem barPiW_simple (i : B) : barPiW (R := R) cs (cs.simple i) = barPi M i := by
  simp [barPiW_def, barPi_eq_neg_hatPi]

/-- Complementary Demazure multiplication law: `hatPiW cs u * hatPiW cs v = hatPiW cs (u ⋆ v)`. -/
@[simp, grind =] theorem hatPiW_mul_hatPiW (u v : W) :
    hatPiW (R := R) cs u * hatPiW cs v = hatPiW cs (cs.demazureMul u v) := by
  rw [hatPiW_def, hatPiW_def, ← map_mul, piW_mul_piW, hatPiW_def]

/-- When lengths add (`ℓ(u * v) = ℓ(u) + ℓ(v)`), `barPiW cs u * barPiW cs v = barPiW cs (u * v)`. -/
theorem barPiW_mul_barPiW_of_length_add {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    barPiW (R := R) cs u * barPiW cs v = barPiW cs (u * v) := by
  rw [barPiW_def, barPiW_def, smul_mul_smul_comm, ← pow_add, ← h, hatPiW_mul_hatPiW,
    CoxeterSystem.demazureMul_eq_mul_of_length_add cs h, ← barPiW_def]

/-- On complementary basis elements, `reverse M R` sends `hatPiW cs w` to `hatPiW cs w⁻¹`. -/
@[simp, grind =] theorem reverse_hatPiW (w : W) : reverse M R (hatPiW cs w) = hatPiW cs w⁻¹ := by
  rw [hatPiW_def, reverse_complementEquiv, reverse_piW, ← hatPiW_def]

/-- On negative basis elements, `reverse M R` sends `barPiW cs w` to `barPiW cs w⁻¹`. -/
@[simp, grind =] theorem reverse_barPiW (w : W) : reverse M R (barPiW cs w) = barPiW cs w⁻¹ := by
  rw [barPiW_def, map_smul, reverse_hatPiW, ← cs.length_inv w, ← barPiW_def]

/-- Left multiplication `barPi M i * barPiW cs w = -barPiW cs w` at a left descent. -/
@[simp, grind =] theorem barPi_mul_barPiW_of_isLeftDescent {w : W} {i : B}
    (h : cs.IsLeftDescent w i) : barPi M (R := R) i * barPiW cs w = -barPiW cs w := by
  rw [barPi_eq_neg_hatPi, barPiW_def, neg_mul, mul_smul_comm, ← hatPiW_simple cs,
    hatPiW_mul_hatPiW, cs.simple_demazureMul, cs.demazureLeftStep_of_isLeftDescent h,
    ← barPiW_def]

/-- Left multiplication `barPi M i * barPiW cs w = barPiW cs (sᵢ * w)` at a left ascent. -/
@[simp, grind =] theorem barPi_mul_barPiW_of_not_isLeftDescent {w : W} {i : B}
    (h : ¬ cs.IsLeftDescent w i) :
    barPi M (R := R) i * barPiW cs w = barPiW cs (cs.simple i * w) := by
  rw [← barPiW_simple cs, barPiW_mul_barPiW_of_length_add cs
    (by rw [cs.not_isLeftDescent_iff.mp h, cs.length_simple, add_comm])]

/-- Right multiplication `barPiW cs w * barPi M i = -barPiW cs w` at a right descent. -/
@[simp, grind =] theorem barPiW_mul_barPi_of_isRightDescent {w : W} {i : B}
    (h : cs.IsRightDescent w i) : barPiW (R := R) cs w * barPi M i = -barPiW cs w := by
  apply (reverseOp M R).injective; apply unop_injective
  simpa using barPi_mul_barPiW_of_isLeftDescent (R := R) cs (cs.isLeftDescent_inv_iff.mpr h)

/-- Right multiplication `barPiW cs w * barPi M i = barPiW cs (w * sᵢ)` at a right ascent. -/
@[simp, grind =] theorem barPiW_mul_barPi_of_not_isRightDescent {w : W} {i : B}
    (h : ¬ cs.IsRightDescent w i) :
    barPiW (R := R) cs w * barPi M i = barPiW cs (w * cs.simple i) := by
  rw [← barPiW_simple cs, barPiW_mul_barPiW_of_length_add cs
    (by rw [cs.not_isRightDescent_iff.mp h, cs.length_simple])]

/-- Left multiplication `pi M i * hatPiW cs w = 0` at a left descent. -/
@[simp, grind =] theorem pi_mul_hatPiW_of_isLeftDescent {w : W} {i : B}
    (h : cs.IsLeftDescent w i) : pi M (R := R) i * hatPiW cs w = 0 := by
  rw [← cs.demazureLeftStep_of_isLeftDescent h, ← cs.simple_demazureMul, ← hatPiW_mul_hatPiW,
    hatPiW_simple, ← mul_assoc, pi_mul_hatPi, zero_mul]

/-- At a left ascent, `pi M i * hatPiW cs w = hatPiW cs w - hatPiW cs (sᵢ * w)`. -/
@[simp, grind =] theorem pi_mul_hatPiW_of_not_isLeftDescent {w : W} {i : B}
    (h : ¬ cs.IsLeftDescent w i) :
    pi M (R := R) i * hatPiW cs w = hatPiW cs w - hatPiW cs (cs.simple i * w) := by
  have hpi : pi M (R := R) i = 1 - hatPi M i := by rw [hatPi_def, sub_sub_cancel]
  rw [hpi, sub_mul, one_mul, ← hatPiW_simple cs, hatPiW_mul_hatPiW, cs.simple_demazureMul,
    cs.demazureLeftStep_of_not_isLeftDescent h]

/-- Right multiplication `hatPiW cs w * pi M i = 0` at a right descent. -/
@[simp, grind =] theorem hatPiW_mul_pi_of_isRightDescent {w : W} {i : B}
    (h : cs.IsRightDescent w i) : hatPiW (R := R) cs w * pi M i = 0 := by
  rw [← cs.demazureRightStep_of_isRightDescent h, ← cs.demazureMul_simple, ← hatPiW_mul_hatPiW,
    hatPiW_simple, mul_assoc, hatPi_mul_pi, mul_zero]

/-- At a right ascent, `hatPiW cs w * pi M i = hatPiW cs w - hatPiW cs (w * sᵢ)`. -/
@[simp, grind =] theorem hatPiW_mul_pi_of_not_isRightDescent {w : W} {i : B}
    (h : ¬ cs.IsRightDescent w i) :
    hatPiW (R := R) cs w * pi M i = hatPiW cs w - hatPiW cs (w * cs.simple i) := by
  have hpi : pi M (R := R) i = 1 - hatPi M i := by rw [hatPi_def, sub_sub_cancel]
  rw [hpi, mul_sub, mul_one, ← hatPiW_simple cs, hatPiW_mul_hatPiW, cs.demazureMul_simple,
    cs.demazureRightStep_of_not_isRightDescent h]

/-- Complementary Demazure `R`-basis `{hatPiW cs w | w : W}` of `ZeroHeckeAlgebra M R`. -/
noncomputable def basisHatPiW : Module.Basis W R (ZeroHeckeAlgebra M R) :=
  (basisPiW (R := R) cs).map (complementEquiv M R).toLinearEquiv

/-- Coercion of `basisHatPiW cs` to a function `W → ZeroHeckeAlgebra M R` equals `hatPiW cs`. -/
@[simp, grind =] theorem coe_basisHatPiW : ⇑(basisHatPiW (R := R) cs) = hatPiW (R := R) cs :=
  funext fun w ↦ by simp [basisHatPiW]

/-- The family `barPiW cs : W → ZeroHeckeAlgebra M R` is `R`-linearly independent. -/
theorem linearIndependent_barPiW : LinearIndependent R (barPiW (R := R) cs) := by
  rw [linearIndependent_iff']; intro s g hg w hw
  have hg' : ∑ u ∈ s, (g u * (-1 : R) ^ cs.length u) • basisHatPiW (R := R) cs u = 0 := by
    simpa only [coe_basisHatPiW, mul_smul, barPiW_def] using hg
  have h0 := linearIndependent_iff'.mp (basisHatPiW (R := R) cs).linearIndependent s
    (fun u ↦ g u * (-1 : R) ^ cs.length u) hg' w hw
  calc g w = g w * ((-1 : R) ^ cs.length w * (-1 : R) ^ cs.length w) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (g w * (-1 : R) ^ cs.length w) * (-1 : R) ^ cs.length w := (mul_assoc _ _ _).symm
    _ = 0 := by rw [h0, zero_mul]

/-- The family `barPiW cs : W → ZeroHeckeAlgebra M R` spans `ZeroHeckeAlgebra M R` over `R`. -/
@[simp] theorem span_range_barPiW : Submodule.span R (Set.range (barPiW (R := R) cs)) = ⊤ := by
  rw [Submodule.eq_top_iff_forall_basis_mem (basisHatPiW (R := R) cs)]; intro w
  rw [coe_basisHatPiW, hatPiW_eq_sign_smul_barPiW]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

/-- Negative Matsumoto `R`-basis `{barPiW cs w | w : W}` of `ZeroHeckeAlgebra M R`. -/
noncomputable def basisBarPiW : Module.Basis W R (ZeroHeckeAlgebra M R) :=
  .mk (linearIndependent_barPiW cs) (span_range_barPiW cs).ge

/-- Coercion of `basisBarPiW cs` to a function `W → ZeroHeckeAlgebra M R` equals `barPiW cs`. -/
@[simp, grind =] theorem coe_basisBarPiW : ⇑(basisBarPiW (R := R) cs) = barPiW (R := R) cs :=
  Module.Basis.coe_mk _ _

/-- Bruhat Möbius expansion of `barPiW cs w` in the Demazure basis `piW cs`. -/
theorem barPiW_eq_sum_bruhatIic (w : W) : barPiW (R := R) cs w =
    ∑ u ∈ CoxeterSystem.bruhatIicFinset cs w,
      (-1 : R) ^ (cs.length w - cs.length u) • piW cs u := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [barPiW_wordProd cs hω, prod_map_barPi_of_isReduced cs hω]

/-- Bruhat Möbius expansion of `hatPiW cs w` in the Demazure basis `piW cs`. -/
theorem hatPiW_eq_sum_bruhatIic (w : W) :
    hatPiW (R := R) cs w =
      ∑ u ∈ CoxeterSystem.bruhatIicFinset cs w, (-1 : R) ^ cs.length u • piW cs u := by
  rw [hatPiW_eq_sign_smul_barPiW, barPiW_eq_sum_bruhatIic, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hle : cs.length u ≤ cs.length w := ((CoxeterSystem.mem_bruhatIicFinset cs).mp hu).length_le
  have hexp : cs.length w + (cs.length w - cs.length u) =
      2 * (cs.length w - cs.length u) + cs.length u := by omega
  rw [smul_smul, ← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Inverse Bruhat transition:
`piW cs w = ∑ u ∈ CoxeterSystem.bruhatIicFinset cs w, barPiW cs u`. -/
theorem piW_eq_sum_bruhatIic_barPiW (w : W) :
    piW (R := R) cs w = ∑ u ∈ CoxeterSystem.bruhatIicFinset cs w, barPiW cs u := by
  rw [← complementEquiv_hatPiW cs w, hatPiW_eq_sum_bruhatIic, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, complementEquiv_piW, ← barPiW_def]
end DualBasesAndBruhatTransitions
end ZeroHeckeAlgebra

end PaperLib
