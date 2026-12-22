module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Order.Heyting.Hom

/-!
# Integral Commutative Residuated Lattices and Nelson Lattices

Bounded integral commutative residuated lattices (`Order.FLewAlgebra`) and involutive Nelson
lattices (`Order.NelsonLattice`), equational characterization, strong and weak negations,
$3$-potency ($a^3 = a^2$), distributivity, Kleene inequality, morphisms and subalgebras
(`Order.NelsonHom`, `Order.NelsonEquiv`, `Order.NelsonSubalgebra`), skeleton Heyting algebra
(`Order.NelsonLattice.IdempotentHeyting`), square congruence quotient
(`Order.NelsonLattice.SqQuotient`), canonical filter (`Order.NelsonLattice.canonicalFilter`),
Sendlewski's reconstruction theorem, and concrete models (`Order.AsNelson`, `Order.NelsonThree`).

## References

* A. Sendlewski (1990), Nelson algebras through Heyting ones: I, Studia Logica 49(1):105-126,
  doi:10.1007/bf00401557 — missing ## References entry in NelsonLattice.lean and
  NelsonTwist.lean.
* S. P. Odintsov (2004), On representation of N4-lattices, Studia Logica 76(3):385-405 —
  Odintsov's subalgebra theorem in NelsonTwist.lean lacks a bibliographic citation.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono (2007), Residuated Lattices: An Algebraic
  Glimpse at Substructural Logics, Studies in Logic and the Foundations of Mathematics 151 —
  missing ## References entry in NelsonLattice.lean for FL_ew-algebras.
* Paula Menchón, Ricardo O. Rodriguez, *Twist-structures isomorphic to modal Nelson lattices*,
  arXiv:2504.08109 (2025) (source licensed under CC BY 4.0).
-/

public section
namespace Order

/-- Bounded integral commutative residuated lattice ($\mathrm{FL}_{ew}$-algebra) with `1 = ⊤`. -/
class FLewAlgebra (A : Type*) extends CommResiduatedLattice A, BoundedOrder A where
  /-- Integrality identity identifying the monoid unit with the top lattice element. -/
  one_eq_top : (1 : A) = ⊤

namespace FLewAlgebra
section Basic
variable {A : Type*} [FLewAlgebra A]
lemma top_eq_one : (⊤ : A) = 1 := one_eq_top.symm

private lemma le_one (a : A) : a ≤ 1 := one_eq_top (A := A) ▸ le_top

theorem mul_le_left (a b : A) : a * b ≤ a := by
  simpa using ResiduatedLattice.mul_mono (le_refl a) (le_one b)

theorem mul_le_right (a b : A) : a * b ≤ b := mul_comm a b ▸ mul_le_left b a

theorem mul_le_inf (a b : A) : a * b ≤ a ⊓ b := le_inf (mul_le_left a b) (mul_le_right a b)

theorem pow_succ_le_pow (a : A) (n : ℕ) : a ^ (n + 1) ≤ a ^ n :=
  pow_succ a n ▸ mul_le_left (a ^ n) a

lemma sq_le_self (a : A) : a ^ 2 ≤ a := sq a ▸ mul_le_left a a

lemma pow_mono {a b : A} (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => pow_succ b n ▸ pow_succ a n ▸ ResiduatedLattice.mul_mono (pow_mono hab n) hab

@[simp, grind =] lemma bot_mul (a : A) : (⊥ : A) * a = ⊥ := le_bot_iff.mp (mul_le_left ⊥ a)

@[simp, grind =] lemma mul_bot (a : A) : a * (⊥ : A) = ⊥ := le_bot_iff.mp (mul_le_right a ⊥)

@[simp, grind =] lemma top_pow (n : ℕ) : (⊤ : A) ^ n = ⊤ := by rw [top_eq_one, one_pow]

@[simp, grind =] theorem top_himp (a : A) : (⊤ : A) ⇨ a = a :=
  top_eq_one (A := A) ▸ CommResiduatedLattice.one_himp a

@[simp, grind =] theorem himp_eq_top_iff {a b : A} : a ⇨ b = ⊤ ↔ a ≤ b := by
  rw [← top_le_iff, top_eq_one, CommResiduatedLattice.one_le_himp_iff]

@[simp, grind =] lemma bot_himp (a : A) : (⊥ : A) ⇨ a = ⊤ := himp_eq_top_iff.mpr bot_le

theorem mul_himp (a b c : A) : (a * b) ⇨ c = a ⇨ (b ⇨ c) := by
  refine le_antisymm ?_ ?_
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← CommResiduatedLattice.mul_le_iff_le_himp,
      ← mul_assoc, mul_comm b a]; exact CommResiduatedLattice.mul_himp_le (a * b) c
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_comm a b, mul_assoc]
    exact CommResiduatedLattice.mul_le_iff_le_himp.mpr
      (CommResiduatedLattice.mul_himp_le a (b ⇨ c))

private lemma himp_anti_left {a b : A} (hab : a ≤ b) (c : A) : b ⇨ c ≤ a ⇨ c :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp
    ((ResiduatedLattice.mul_mono hab le_rfl).trans (CommResiduatedLattice.mul_himp_le b c))

private lemma himp_mono_right (a : A) {b c : A} (hbc : b ≤ c) : a ⇨ b ≤ a ⇨ c :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp ((CommResiduatedLattice.mul_himp_le a b).trans hbc)

/-- Strong (residual) negation `sneg a := a ⇨ ⊥` in an `FLewAlgebra`. -/
def sneg (a : A) : A := a ⇨ ⊥

lemma sneg_def : (sneg : A → A) = fun a ↦ a ⇨ ⊥ := by rfl

@[grind =] lemma sneg_eq_himp_bot (a : A) : sneg a = a ⇨ ⊥ := by rfl

@[simp, grind =] lemma sneg_top : sneg (⊤ : A) = ⊥ := by rw [sneg_eq_himp_bot, top_himp]

@[simp, grind =] lemma sneg_bot : sneg (⊥ : A) = ⊤ := by rw [sneg_eq_himp_bot, bot_himp]

theorem sneg_anti : Antitone (sneg : A → A) := fun _ _ h ↦ himp_anti_left h ⊥

lemma le_sneg_iff {a b : A} : a ≤ sneg b ↔ b * a = ⊥ := by
  rw [sneg_eq_himp_bot, ← CommResiduatedLattice.mul_le_iff_le_himp, le_bot_iff]

@[simp, grind =] theorem mul_sneg_le_bot (a : A) : a * sneg a = ⊥ := le_sneg_iff.mp le_rfl

@[simp, grind =] lemma sneg_mul_self (a : A) : sneg a * a = ⊥ := mul_comm _ a ▸ mul_sneg_le_bot a

@[simp, grind =] theorem sneg_sup (a b : A) : sneg (a ⊔ b) = sneg a ⊓ sneg b := by
  simpa [sneg_eq_himp_bot, CommResiduatedLattice.ldiv_eq_himp] using
    ResiduatedLattice.sup_ldiv a b ⊥

private lemma sneg_mul (a b : A) : sneg (a * b) = a ⇨ sneg b := by
  rw [sneg_eq_himp_bot, sneg_eq_himp_bot, mul_himp]
end Basic
/-- Equational characterization of residuation on a bounded commutative monoid-lattice with
`1 = ⊤`: `imp` is the residual of `*` iff currying, modus ponens, and meet-top hold. -/
theorem residuation_iff_equational {A : Type*} [Lattice A] [BoundedOrder A] [CommMonoid A]
    (hone : (1 : A) = ⊤) (imp : A → A → A) :
    (∀ a b c : A, a * b ≤ c ↔ b ≤ imp a c) ↔
      (∀ a b c : A, imp (a * b) c = imp a (imp b c)) ∧
      (∀ a b : A, (a * imp a b) ⊔ b = b) ∧ (∀ a b : A, imp (a ⊓ b) b = ⊤) := by
  refine ⟨fun hres ↦ ⟨fun a b c ↦ le_antisymm ?_ ?_,
    fun a b ↦ sup_eq_right.mpr ((hres a (imp a b) b).mpr le_rfl), fun a b ↦ ?_⟩, ?_⟩
  · rw [← hres, ← hres, ← mul_assoc, mul_comm b a]; exact (hres (a * b) _ c).mpr le_rfl
  · rw [← hres, mul_comm a b, mul_assoc]; exact (hres b _ c).mpr ((hres a _ _).mpr le_rfl)
  · exact top_le_iff.mp (hone ▸ (hres (a ⊓ b) 1 b).mp (by rw [mul_one]; exact inf_le_right))
  · rintro ⟨h1, h2, h3⟩
    have htop : ∀ x y : A, imp x y = ⊤ ↔ x ≤ y := fun x y ↦
      ⟨fun hxy ↦ by calc x = x * imp x y := by rw [hxy, ← hone, mul_one]
          _ ≤ (x * imp x y) ⊔ y := le_sup_left
          _ = y := h2 x y,
        fun hxy ↦ inf_eq_left.mpr hxy ▸ h3 x y⟩
    exact fun a b c ↦ by rw [← htop, mul_comm, h1, htop]

/-- Construct an `FLewAlgebra` from its purely equational identities. -/
@[instance_reducible]
def ofEquational {A : Type*} [Lattice A] [BoundedOrder A] [CommMonoid A] (hone : (1 : A) = ⊤)
    (imp : A → A → A) (h1 : ∀ a b c : A, imp (a * b) c = imp a (imp b c))
    (h2 : ∀ a b : A, (a * imp a b) ⊔ b = b) (h3 : ∀ a b : A, imp (a ⊓ b) b = ⊤) : FLewAlgebra A :=
  { himp := imp, one_eq_top := hone,
    mul_le_iff_le_himp := (residuation_iff_equational hone imp).mpr ⟨h1, h2, h3⟩ _ _ _ }
end FLewAlgebra
/-- A Nelson lattice is an involutive `FLewAlgebra` satisfying the Nelson residuation identity
`((a ^ 2 ⇨ b) ⊓ ((sneg b) ^ 2 ⇨ sneg a)) ⇨ (a ⇨ b) = ⊤`. -/
class NelsonLattice (A : Type*) extends FLewAlgebra A where
  /-- Double strong negation involution `sneg (sneg a) = a`. -/
  sneg_sneg : ∀ a : A, FLewAlgebra.sneg (FLewAlgebra.sneg a) = a
  /-- Nelson's characteristic axiom relating residual implication to squared antecedents. -/
  nelson_ax : ∀ a b : A,
    ((a ^ 2 ⇨ b) ⊓ ((FLewAlgebra.sneg b) ^ 2 ⇨ FLewAlgebra.sneg a)) ⇨ (a ⇨ b) = ⊤
attribute [simp, grind =] NelsonLattice.sneg_sneg
namespace NelsonLattice
open FLewAlgebra
section Calculus
variable {A : Type*} [NelsonLattice A]
lemma sneg_injective : Function.Injective (sneg : A → A) := fun _ _ h ↦ by
  simpa using congr_arg sneg h

@[simp, grind =] lemma sneg_eq_sneg_iff {a b : A} : sneg a = sneg b ↔ a = b :=
  sneg_injective.eq_iff

@[simp, grind =] lemma sneg_le_sneg_iff {a b : A} : sneg a ≤ sneg b ↔ b ≤ a :=
  ⟨fun h ↦ by simpa using sneg_anti h, fun h ↦ sneg_anti h⟩

@[simp, grind =] theorem sneg_inf (a b : A) : sneg (a ⊓ b) = sneg a ⊔ sneg b :=
  sneg_injective (by simp)

theorem himp_sneg_symm (a b : A) : a ⇨ sneg b = b ⇨ sneg a := by
  rw [← FLewAlgebra.sneg_mul, mul_comm, FLewAlgebra.sneg_mul]

theorem himp_eq_sneg_mul_sneg (a b : A) : a ⇨ b = sneg (a * sneg b) := by
  rw [FLewAlgebra.sneg_mul, sneg_sneg]

theorem mul_eq_sneg_himp_sneg (a b : A) : a * b = sneg (a ⇨ sneg b) := by
  rw [← FLewAlgebra.sneg_mul, sneg_sneg]

@[simp, grind =] theorem himp_contrapos (a b : A) : sneg b ⇨ sneg a = a ⇨ b := by
  rw [himp_sneg_symm, sneg_sneg]

theorem nelson_le (a b : A) : (a ^ 2 ⇨ b) ⊓ ((sneg b) ^ 2 ⇨ sneg a) ≤ a ⇨ b :=
  FLewAlgebra.himp_eq_top_iff.mp (nelson_ax a b)

private lemma le_of_sq_le_of_sneg_sq_le {a b : A} (h1 : a ^ 2 ≤ b) (h2 : (sneg b) ^ 2 ≤ sneg a) :
    a ≤ b := by
  rw [← FLewAlgebra.himp_eq_top_iff, ← top_le_iff]
  have h1' := FLewAlgebra.himp_eq_top_iff.mpr h1; have h2' := FLewAlgebra.himp_eq_top_iff.mpr h2
  exact (by rw [h1', h2', inf_idem] : (⊤ : A) = _).le.trans (nelson_le a b)

/-- Sendlewski's order characterization: `a ≤ b ↔ a ^ 2 ≤ b ^ 2 ∧ (sneg b) ^ 2 ≤ (sneg a) ^ 2`. -/
theorem le_iff_sq_le_and_sneg_sq_le {a b : A} :
    a ≤ b ↔ a ^ 2 ≤ b ^ 2 ∧ (sneg b) ^ 2 ≤ (sneg a) ^ 2 :=
  ⟨fun h ↦ ⟨pow_mono h 2, pow_mono (sneg_anti h) 2⟩,
    fun ⟨h1, h2⟩ ↦ le_of_sq_le_of_sneg_sq_le (h1.trans (sq_le_self b))
      (h2.trans (sq_le_self (sneg a)))⟩

theorem eq_of_sq_eq_of_sneg_sq_eq {a b : A} (h1 : a ^ 2 = b ^ 2)
    (h2 : (sneg a) ^ 2 = (sneg b) ^ 2) : a = b :=
  le_antisymm (le_iff_sq_le_and_sneg_sq_le.mpr ⟨h1.le, h2.ge⟩)
    (le_iff_sq_le_and_sneg_sq_le.mpr ⟨h1.ge, h2.le⟩)

/-- Three-potency law `a ^ 3 = a ^ 2` in every Nelson lattice. -/
@[simp, grind =] theorem pow_three_eq_sq (a : A) : a ^ 3 = a ^ 2 := by
  refine le_antisymm (pow_succ_le_pow a 2) ?_
  rw [sq, CommResiduatedLattice.mul_le_iff_le_himp]
  refine le_of_sq_le_of_sneg_sq_le (by rw [← CommResiduatedLattice.mul_le_iff_le_himp,
    mul_comm, ← pow_succ]) ?_
  rw [himp_eq_sneg_mul_sneg, sneg_sneg, le_sneg_iff]
  have hcalc : a * (a * sneg (a ^ 3)) ^ 2 = a ^ 3 * (sneg (a ^ 3)) ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_left_comm, mul_comm]
  exact le_bot_iff.mp (hcalc ▸
    (ResiduatedLattice.mul_mono le_rfl (sq_le_self _)).trans (mul_sneg_le_bot (a ^ 3)).le)

private lemma pow_eq_sq_of_ge_two {n : ℕ} (hn : 2 ≤ n) (a : A) : a ^ n = a ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [pow_succ, ih, ← pow_succ, pow_three_eq_sq]

@[simp, grind =] theorem sq_idem (a : A) : (a ^ 2) ^ 2 = a ^ 2 :=
  pow_mul a 2 2 ▸ pow_eq_sq_of_ge_two (by decide) a

lemma sq_le_sq_of_sq_le {a b : A} (h : a ^ 2 ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simpa only [sq_idem] using pow_mono h 2

theorem sq_himp_sq_eq_top_of_sq_himp_eq_top {a b : A} (h : a ^ 2 ⇨ b = ⊤) : a ^ 2 ⇨ b ^ 2 = ⊤ :=
  FLewAlgebra.himp_eq_top_iff.mpr (sq_le_sq_of_sq_le (FLewAlgebra.himp_eq_top_iff.mp h))

theorem inf_sq_eq_sq_mul_sq (a b : A) : (a ⊓ b) ^ 2 = a ^ 2 * b ^ 2 :=
  le_antisymm ((by rw [← sq, sq_idem] : (a ⊓ b) ^ 2 = _).le.trans
    (ResiduatedLattice.mul_mono (pow_mono inf_le_left 2) (pow_mono inf_le_right 2)))
    (mul_pow a b 2 ▸ pow_mono (mul_le_inf a b) 2)

theorem mul_sq_eq_inf_sq (a b : A) : (a * b) ^ 2 = (a ⊓ b) ^ 2 := by
  rw [mul_pow, inf_sq_eq_sq_mul_sq]

/-- Squaring distributes over binary joins: `(a ⊔ b) ^ 2 = a ^ 2 ⊔ b ^ 2`. -/
theorem sup_sq_eq_sq_sup_sq (a b : A) : (a ⊔ b) ^ 2 = a ^ 2 ⊔ b ^ 2 := by
  refine le_antisymm ?_ (sup_le (pow_mono le_sup_left 2) (pow_mono le_sup_right 2))
  have hsq : (a ⊔ b) ^ 2 ≤ (a ^ 2 ⊔ b ^ 2) ⊔ a * b := by
    rw [sq, ResiduatedLattice.sup_mul, ResiduatedLattice.mul_sup, ResiduatedLattice.mul_sup,
      ← sq, ← sq, mul_comm b a]
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  calc (a ⊔ b) ^ 2 = (a ⊔ b) ^ 2 * (a ⊔ b) := by rw [← pow_succ, pow_three_eq_sq]
    _ ≤ ((a ^ 2 ⊔ b ^ 2) ⊔ a * b) * (a ⊔ b) := ResiduatedLattice.mul_mono hsq le_rfl
    _ = (a ^ 2 ⊔ b ^ 2) * (a ⊔ b) ⊔ ((a * b) * a ⊔ (a * b) * b) := by
        rw [ResiduatedLattice.sup_mul, ResiduatedLattice.mul_sup (a * b)]
    _ ≤ a ^ 2 ⊔ b ^ 2 := sup_le (mul_le_left _ _) (sup_le
        (by rw [mul_comm a b, mul_assoc, ← sq]; exact (mul_le_right _ _).trans le_sup_left)
        (by rw [mul_assoc, ← sq]; exact (mul_le_right _ _).trans le_sup_right))

theorem inf_sup_left (a b c : A) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  apply eq_of_sq_eq_of_sneg_sq_eq
  · rw [inf_sq_eq_sq_mul_sq, sup_sq_eq_sq_sup_sq, ResiduatedLattice.mul_sup,
      ← inf_sq_eq_sq_mul_sq, ← inf_sq_eq_sq_mul_sq, ← sup_sq_eq_sq_sup_sq]
  · rw [sneg_inf, sneg_sup, sup_sq_eq_sq_sup_sq, inf_sq_eq_sq_mul_sq, sneg_sup, sneg_inf,
      sneg_inf, inf_sq_eq_sq_mul_sq, sup_sq_eq_sq_sup_sq, sup_sq_eq_sq_sup_sq]
    refine le_antisymm (sup_le ?_ (ResiduatedLattice.mul_mono le_sup_right le_sup_right)) ?_
    · exact (by rw [← sq, sq_idem] : (sneg a) ^ 2 = _).le.trans
        (ResiduatedLattice.mul_mono le_sup_left le_sup_left)
    · rw [ResiduatedLattice.sup_mul, ResiduatedLattice.mul_sup ((sneg b) ^ 2)]
      exact sup_le ((mul_le_left _ _).trans le_sup_left)
        (sup_le ((mul_le_right _ _).trans le_sup_left) le_sup_right)

/-- Every Nelson lattice has an underlying distributive lattice. -/
instance (priority := 100) toDistribLattice : DistribLattice A :=
  DistribLattice.ofInfSupLe fun a b c ↦ (inf_sup_left a b c).le

private lemma inf_sneg_sq (a : A) : (a ⊓ sneg a) ^ 2 = ⊥ :=
  le_bot_iff.mp (inf_sq_eq_sq_mul_sq a (sneg a) ▸
    (ResiduatedLattice.mul_mono (sq_le_self a) (sq_le_self _)).trans (mul_sneg_le_bot a).le)

/-- Kleene regularity inequality `a ⊓ sneg a ≤ b ⊔ sneg b`. -/
theorem kleene_ineq (a b : A) : a ⊓ sneg a ≤ b ⊔ sneg b :=
  le_iff_sq_le_and_sneg_sq_le.mpr ⟨(inf_sneg_sq a).trans_le bot_le,
    by rw [sneg_sup, sneg_sneg, inf_comm, inf_sneg_sq]; exact bot_le⟩

private lemma sneg_le_self_iff_sneg_sq_eq_bot {b : A} : sneg b ≤ b ↔ (sneg b) ^ 2 = ⊥ :=
  ⟨fun h ↦ by rw [← inf_eq_right.mpr h, inf_sneg_sq],
    fun h ↦ by rw [le_iff_sq_le_and_sneg_sq_le, sneg_sneg, h]; exact ⟨bot_le, bot_le⟩⟩
end Calculus
end NelsonLattice

/-- Bundled homomorphism between Nelson lattices preserving `⊔`, `⊓`, `*`, `⇨`, and `⊥`. -/
structure NelsonHom (A B : Type*) [NelsonLattice A] [NelsonLattice B] where
  /-- Underlying function of a Nelson lattice homomorphism. -/ toFun : A → B
  /-- Preservation of binary joins. -/ map_sup' : ∀ a b : A, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of binary meets. -/ map_inf' : ∀ a b : A, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of monoid multiplication. -/
  map_mul' : ∀ a b : A, toFun (a * b) = toFun a * toFun b
  /-- Preservation of residual implication. -/
  map_himp' : ∀ a b : A, toFun (a ⇨ b) = toFun a ⇨ toFun b
  /-- Preservation of bottom element. -/ map_bot' : toFun ⊥ = ⊥

namespace NelsonHom
section API
variable {A B C : Type*} [NelsonLattice A] [NelsonLattice B] [NelsonLattice C]
instance instFunLike : FunLike (NelsonHom A B) A B where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] lemma ext {f g : NelsonHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h
section Simp
variable (f : NelsonHom A B)
@[simp, grind =] lemma map_sup (a b : A) : f (a ⊔ b) = f a ⊔ f b := f.map_sup' a b

@[simp, grind =] lemma map_inf (a b : A) : f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b

@[simp, grind =] lemma map_mul (a b : A) : f (a * b) = f a * f b := f.map_mul' a b

@[simp, grind =] lemma map_himp (a b : A) : f (a ⇨ b) = f a ⇨ f b := f.map_himp' a b

@[simp, grind =] lemma map_bot : f ⊥ = ⊥ := f.map_bot'

@[simp, grind =] lemma map_top : f ⊤ = ⊤ := by
  rw [← FLewAlgebra.bot_himp (⊥ : A), map_himp, map_bot, FLewAlgebra.bot_himp]

@[simp, grind =] lemma map_one : f 1 = 1 := by
  rw [FLewAlgebra.one_eq_top, map_top, FLewAlgebra.one_eq_top]

@[simp, grind =] lemma map_sneg (a : A) : f (FLewAlgebra.sneg a) = FLewAlgebra.sneg (f a) := by
  rw [FLewAlgebra.sneg_eq_himp_bot, map_himp, map_bot, ← FLewAlgebra.sneg_eq_himp_bot]

@[simp, grind =] lemma map_pow (a : A) : ∀ n : ℕ, f (a ^ n) = f a ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, map_mul, map_pow a n, pow_succ]
end Simp
variable (A) in
/-- Identity Nelson homomorphism on `A`. -/
def id : NelsonHom A A :=
  ⟨fun a ↦ a, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

@[simp, grind =] lemma id_apply (a : A) : id A a = a := by rfl

/-- Composition of Nelson homomorphisms. -/
def comp (g : NelsonHom B C) (f : NelsonHom A B) : NelsonHom A C :=
  ⟨fun a ↦ g (f a), fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, by simp⟩

@[simp, grind =] lemma comp_apply (g : NelsonHom B C) (f : NelsonHom A B) (a : A) :
    g.comp f a = g (f a) := by rfl
end API
end NelsonHom
/-- Bundled isomorphism between Nelson lattices. -/
structure NelsonEquiv (A B : Type*) [NelsonLattice A] [NelsonLattice B] extends
    NelsonHom A B where
  /-- Inverse map `B → A`. -/ invFun : B → A
  /-- Left inverse proof. -/ left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse proof. -/ right_inv : Function.RightInverse invFun toFun
namespace NelsonEquiv
section API
variable {A B C : Type*} [NelsonLattice A] [NelsonLattice B] [NelsonLattice C]
/-- Convert a Nelson equivalence to an underlying bijection `A ≃ B`. -/
def toEquiv (e : NelsonEquiv A B) : A ≃ B := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

instance instEquivLike : EquivLike (NelsonEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; simp only [mk.injEq]; exact ⟨DFunLike.coe_injective h₁, h₂⟩

@[ext] lemma ext {e₁ e₂ : NelsonEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
section Simp
variable (e : NelsonEquiv A B)
@[simp, grind =] lemma map_sup (a b : A) : e (a ⊔ b) = e a ⊔ e b := e.toNelsonHom.map_sup a b

@[simp, grind =] lemma map_inf (a b : A) : e (a ⊓ b) = e a ⊓ e b := e.toNelsonHom.map_inf a b

@[simp, grind =] lemma map_mul (a b : A) : e (a * b) = e a * e b := e.toNelsonHom.map_mul a b

@[simp, grind =] lemma map_himp (a b : A) : e (a ⇨ b) = e a ⇨ e b := e.toNelsonHom.map_himp a b

@[simp, grind =] lemma map_bot : e ⊥ = ⊥ := e.toNelsonHom.map_bot

@[simp, grind =] lemma map_top : e ⊤ = ⊤ := e.toNelsonHom.map_top

@[simp, grind =] lemma map_sneg (a : A) : e (FLewAlgebra.sneg a) = FLewAlgebra.sneg (e a) :=
  e.toNelsonHom.map_sneg a

@[simp, grind =] lemma map_le_map_iff {a b : A} : e a ≤ e b ↔ a ≤ b := by
  rw [← sup_eq_right, ← map_sup, (EquivLike.injective e).eq_iff, sup_eq_right]

/-- Convert a Nelson equivalence to an order isomorphism `A ≃o B`. -/
def toOrderIso : A ≃o B := ⟨e.toEquiv, e.map_le_map_iff⟩

/-- Inverse of a Nelson equivalence. -/
def symm : NelsonEquiv B A :=
  have hr : ∀ z : B, e (e.invFun z) = z := e.right_inv
  { toFun := e.invFun, invFun := e.toFun, left_inv := e.right_inv, right_inv := e.left_inv,
    map_sup' := fun _ _ ↦ EquivLike.injective e (by rw [map_sup, hr, hr, hr]),
    map_inf' := fun _ _ ↦ EquivLike.injective e (by rw [map_inf, hr, hr, hr]),
    map_mul' := fun _ _ ↦ EquivLike.injective e (by rw [map_mul, hr, hr, hr]),
    map_himp' := fun _ _ ↦ EquivLike.injective e (by rw [map_himp, hr, hr, hr]),
    map_bot' := EquivLike.injective e (by rw [map_bot, hr]) }

@[simp, grind =] lemma symm_apply_apply (a : A) : e.symm (e a) = a := e.left_inv a

@[simp, grind =] lemma apply_symm_apply (b : B) : e (e.symm b) = b := e.right_inv b
end Simp
variable (A) in
/-- Reflexive Nelson equivalence on `A`. -/
def refl : NelsonEquiv A A := ⟨NelsonHom.id A, fun a ↦ a, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Transitive composition of Nelson equivalences. -/
def trans (e₁ : NelsonEquiv A B) (e₂ : NelsonEquiv B C) : NelsonEquiv A C :=
  let eqv := e₁.toEquiv.trans e₂.toEquiv
  ⟨e₂.toNelsonHom.comp e₁.toNelsonHom, eqv.invFun, eqv.left_inv, eqv.right_inv⟩

/-- Construct a `NelsonEquiv` from a bijective `NelsonHom`. -/
noncomputable def ofBijective (f : NelsonHom A B) (hf : Function.Bijective f) :
    NelsonEquiv A B :=
  let eqv := Equiv.ofBijective f hf
  ⟨f, eqv.invFun, eqv.left_inv, eqv.right_inv⟩
end API
end NelsonEquiv
/-- Bundled subalgebra of a Nelson lattice closed under `⊤`, `⊥`, `⊔`, `⊓`, `*`, and `⇨`. -/
structure NelsonSubalgebra (A : Type*) [NelsonLattice A] where
  /-- Carrier subset of the subalgebra. -/ carrier : Set A
  /-- Closure under `⊤`. -/ top_mem' : (⊤ : A) ∈ carrier
  /-- Closure under `⊥`. -/ bot_mem' : (⊥ : A) ∈ carrier
  /-- Closure under binary joins. -/
  sup_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a ⊔ b ∈ carrier
  /-- Closure under binary meets. -/
  inf_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  /-- Closure under monoid multiplication. -/
  mul_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under residual implication. -/
  himp_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a ⇨ b ∈ carrier
namespace NelsonSubalgebra
section API
variable {A : Type*} [NelsonLattice A]
instance instSetLike : SetLike (NelsonSubalgebra A) A where
  coe := carrier; coe_injective S T h := by cases S; cases T; congr

instance instPartialOrder : PartialOrder (NelsonSubalgebra A) := .ofSetLike (NelsonSubalgebra A)

@[ext] lemma ext {S T : NelsonSubalgebra A} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h
section Mem
variable (S : NelsonSubalgebra A)
@[simp] lemma top_mem : (⊤ : A) ∈ S := S.top_mem'

@[simp] lemma bot_mem : (⊥ : A) ∈ S := S.bot_mem'

lemma sup_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S := S.sup_mem' ha hb

lemma inf_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := S.inf_mem' ha hb

lemma mul_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := S.mul_mem' ha hb

lemma himp_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⇨ b ∈ S := S.himp_mem' ha hb

lemma sneg_mem {a : A} (ha : a ∈ S) : FLewAlgebra.sneg a ∈ S :=
  FLewAlgebra.sneg_eq_himp_bot a ▸ S.himp_mem ha S.bot_mem

instance instFLewAlgebraCoe : FLewAlgebra S where
  toPartialOrder := PartialOrder.lift ((↑) : S → A) Subtype.coe_injective
  sup a b := ⟨a.val ⊔ b.val, S.sup_mem a.property b.property⟩; inf a b :=
      ⟨a.val ⊓ b.val, S.inf_mem a.property b.property⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val); sup_le _ _ _ := sup_le
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val); le_inf _ _ _ := le_inf
  top := ⟨⊤, S.top_mem⟩; le_top _ := le_top; bot := ⟨⊥, S.bot_mem⟩; bot_le _ := bot_le
  one := ⟨1, FLewAlgebra.one_eq_top (A := A) ▸ S.top_mem⟩
  mul a b := ⟨a.val * b.val, S.mul_mem a.property b.property⟩; himp a b :=
      ⟨a.val ⇨ b.val, S.himp_mem a.property b.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val); mul_one a := Subtype.ext (mul_one a.val)
  mul_comm a b := Subtype.ext (mul_comm a.val b.val)
  mul_le_iff_le_himp := CommResiduatedLattice.mul_le_iff_le_himp
  one_eq_top := Subtype.ext FLewAlgebra.one_eq_top
end Mem
section Val
variable {S : NelsonSubalgebra A}
@[simp, norm_cast] lemma val_top : ((⊤ : S) : A) = ⊤ := by rfl

@[simp, norm_cast] lemma val_bot : ((⊥ : S) : A) = ⊥ := by rfl

@[simp, norm_cast] lemma val_sup (a b : S) : ((a ⊔ b : S) : A) = (a : A) ⊔ b := by rfl

@[simp, norm_cast] lemma val_inf (a b : S) : ((a ⊓ b : S) : A) = (a : A) ⊓ b := by rfl

@[simp, norm_cast] lemma val_mul (a b : S) : ((a * b : S) : A) = (a : A) * b := by rfl

@[simp, norm_cast] lemma val_himp (a b : S) : ((a ⇨ b : S) : A) = (a : A) ⇨ b := by rfl

@[simp, norm_cast] lemma val_sneg (a : S) :
    ((FLewAlgebra.sneg a : S) : A) = FLewAlgebra.sneg (a : A) := by
  rw [FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot, val_himp, val_bot]

@[simp, norm_cast] lemma val_pow (a : S) : ∀ n : ℕ, ((a ^ n : S) : A) = (a : A) ^ n
  | 0 => by simp only [pow_zero]; rfl
  | n + 1 => by rw [pow_succ, pow_succ, val_mul, val_pow a n]
end Val
instance instNelsonLatticeCoe (S : NelsonSubalgebra A) : NelsonLattice S where
  sneg_sneg _ := Subtype.ext (by simp)
  nelson_ax a b := Subtype.ext (by
    rw [val_himp, val_inf, val_himp, val_himp, val_himp, val_pow, val_pow, val_sneg, val_sneg,
      val_top]; exact NelsonLattice.nelson_ax a.val b.val)

/-- Canonical inclusion homomorphism `S → A` of a `NelsonSubalgebra`. -/
def subtype (S : NelsonSubalgebra A) : NelsonHom S A :=
  ⟨Subtype.val, fun _ _ ↦ by rfl, fun _ _ ↦ by rfl, fun _ _ ↦ by rfl, fun _ _ ↦ by rfl, by rfl⟩
end API
end NelsonSubalgebra
namespace NelsonLattice
open FLewAlgebra
section NimpAndWneg
variable {A : Type*} [NelsonLattice A]
/-- Nelson constructive implication `nimp a b := a ^ 2 ⇨ b`. -/
def nimp (a b : A) : A := a ^ 2 ⇨ b

lemma nimp_def : (nimp : A → A → A) = fun a b ↦ a ^ 2 ⇨ b := by rfl

@[grind =] lemma nimp_eq (a b : A) : nimp a b = a ^ 2 ⇨ b := by rfl

/-- Weak negation `wneg a := a ^ 2 ⇨ ⊥` in a Nelson lattice. -/
def wneg (a : A) : A := a ^ 2 ⇨ ⊥

lemma wneg_def : (wneg : A → A) = fun a ↦ a ^ 2 ⇨ ⊥ := by rfl

@[grind =] lemma wneg_eq (a : A) : wneg a = a ^ 2 ⇨ ⊥ := by rfl

@[simp, grind =] theorem sneg_wneg (a : A) : sneg (wneg a) = a ^ 2 := by
  rw [wneg_eq, ← sneg_eq_himp_bot, sneg_sneg]

theorem himp_eq_nimp_inf (a b : A) : a ⇨ b = nimp a b ⊓ nimp (sneg b) (sneg a) := by
  rw [nimp_eq, nimp_eq]
  refine le_antisymm (le_inf (FLewAlgebra.himp_anti_left (sq_le_self a) b) ?_) (nelson_le a b)
  rw [← himp_contrapos a b]; exact FLewAlgebra.himp_anti_left (sq_le_self (sneg b)) (sneg a)

theorem mul_eq_sneg_nimp_sup (a b : A) :
    a * b = sneg (nimp a (sneg b)) ⊔ sneg (nimp b (sneg a)) := by
  rw [mul_eq_sneg_himp_sneg, himp_eq_nimp_inf a (sneg b), sneg_sneg, sneg_inf]

private lemma nimp_sq_eq_sq_himp_sq (a b : A) : (nimp a b) ^ 2 = (a ^ 2 ⇨ b ^ 2) ^ 2 := by
  refine le_antisymm (sq_le_sq_of_sq_le ?_)
    (pow_mono (FLewAlgebra.himp_mono_right (a ^ 2) (sq_le_self b)) 2)
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  calc a ^ 2 * (nimp a b) ^ 2 = (a ^ 2 * (a ^ 2 ⇨ b)) ^ 2 := by rw [mul_pow, sq_idem, nimp_eq]
    _ ≤ b ^ 2 := pow_mono (CommResiduatedLattice.mul_himp_le (a ^ 2) b) 2
end NimpAndWneg
/-- Skeleton `IdempotentHeyting A` ($H^*$) of idempotent elements `a ^ 2 = a` in `A`. -/
structure IdempotentHeyting (A : Type*) [NelsonLattice A] where
  /-- Underlying element of `A`. -/ val : A
  /-- Multiplicative idempotence `val ^ 2 = val`. -/ property : val ^ 2 = val
namespace IdempotentHeyting
section API
variable {A : Type*} [NelsonLattice A]
@[ext] lemma ext {x y : IdempotentHeyting A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instCoeOut : CoeOut (IdempotentHeyting A) A := ⟨IdempotentHeyting.val⟩

instance instHeytingAlgebra : HeytingAlgebra (IdempotentHeyting A) where
  le x y := x.val ≤ y.val; lt x y := x.val < y.val
  le_refl x := le_refl x.val; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂); lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  top := ⟨⊤, top_pow 2⟩; le_top _ := le_top; bot := ⟨⊥, by rw [sq, bot_mul]⟩; bot_le _ := bot_le
  sup x y := ⟨x.val ⊔ y.val, by rw [sup_sq_eq_sq_sup_sq, x.property, y.property]⟩
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val); sup_le _ _ _ := sup_le
  inf x y := ⟨x.val * y.val, by rw [mul_pow, x.property, y.property]⟩
  inf_le_left x y := mul_le_left x.val y.val; inf_le_right x y := mul_le_right x.val y.val
  le_inf x y z hxy hxz :=
    (by rw [← sq, x.property] : x.val = x.val * x.val).le.trans
      (ResiduatedLattice.mul_mono hxy hxz)
  himp x y := ⟨(x.val ⇨ y.val) ^ 2, sq_idem _⟩
  le_himp_iff z x y := ⟨fun h ↦ mul_comm x.val z.val ▸
      CommResiduatedLattice.mul_le_iff_le_himp.mpr (h.trans (sq_le_self _)),
    fun h ↦ z.property ▸ pow_mono
      (CommResiduatedLattice.mul_le_iff_le_himp.mp (mul_comm z.val x.val ▸ h)) 2⟩
  compl x := ⟨(sneg x.val) ^ 2, sq_idem _⟩
  himp_bot x := ext (by change (x.val ⇨ ⊥) ^ 2 = (sneg x.val) ^ 2; rw [sneg_eq_himp_bot])

lemma le_def {x y : IdempotentHeyting A} : x ≤ y ↔ x.val ≤ y.val := by rfl

@[simp, grind =] lemma val_top : (⊤ : IdempotentHeyting A).val = ⊤ := by rfl

@[simp, grind =] lemma val_bot : (⊥ : IdempotentHeyting A).val = ⊥ := by rfl

@[simp, grind =] lemma val_sup (x y : IdempotentHeyting A) : (x ⊔ y).val = x.val ⊔ y.val := by rfl

@[simp, grind =] lemma val_inf (x y : IdempotentHeyting A) : (x ⊓ y).val = x.val * y.val := by rfl

@[simp, grind =] lemma val_himp (x y : IdempotentHeyting A) :
    (x ⇨ y).val = (x.val ⇨ y.val) ^ 2 := by rfl

@[simp, grind =] lemma val_compl (x : IdempotentHeyting A) : (xᶜ).val = (sneg x.val) ^ 2 := by rfl
end API
end IdempotentHeyting
/-- Equivalence relation `a ≡ b ↔ a ^ 2 = b ^ 2` on a Nelson lattice `A`. -/
def sqSetoid (A : Type*) [NelsonLattice A] : Setoid A where
  r a b := a ^ 2 = b ^ 2; iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
section SqSetoidAPI
variable {A : Type*} [NelsonLattice A]
@[simp, grind =] lemma sqSetoid_rel {a b : A} : (sqSetoid A).r a b ↔ a ^ 2 = b ^ 2 := by rfl

theorem sqSetoid_congr {a₁ a₂ b₁ b₂ : A} (ha : (sqSetoid A).r a₁ a₂)
    (hb : (sqSetoid A).r b₁ b₂) :
    (sqSetoid A).r (a₁ ⊔ b₁) (a₂ ⊔ b₂) ∧ (sqSetoid A).r (a₁ ⊓ b₁) (a₂ ⊓ b₂) ∧
      (sqSetoid A).r (a₁ * b₁) (a₂ * b₂) ∧ (sqSetoid A).r (nimp a₁ b₁) (nimp a₂ b₂) ∧
      (sqSetoid A).r (wneg a₁) (wneg a₂) := by
  rw [sqSetoid_rel] at ha hb; simp only [sqSetoid_rel]
  exact ⟨by rw [sup_sq_eq_sq_sup_sq, ha, hb, ← sup_sq_eq_sq_sup_sq],
    by rw [inf_sq_eq_sq_mul_sq, ha, hb, ← inf_sq_eq_sq_mul_sq],
    by rw [mul_pow, ha, hb, ← mul_pow],
    by rw [nimp_sq_eq_sq_himp_sq, ha, hb, ← nimp_sq_eq_sq_himp_sq],
    by rw [wneg_eq, ha, ← wneg_eq]⟩
end SqSetoidAPI
/-- Quotient `SqQuotient A` identifying elements of `A` with equal squares. -/
structure SqQuotient (A : Type*) [NelsonLattice A] where
  /-- Constructor wrapping a `Quotient (sqSetoid A)` class. -/ ofQuot ::
  /-- Underlying `Quotient (sqSetoid A)` representative. -/ valQuot : Quotient (sqSetoid A)
namespace SqQuotient
section API
variable {A : Type*} [NelsonLattice A]
@[ext] lemma ext {q₁ q₂ : SqQuotient A} (h : q₁.valQuot = q₂.valQuot) : q₁ = q₂ := by
  cases q₁; cases q₂; congr

/-- Canonical projection `A → SqQuotient A`. -/
def mk (a : A) : SqQuotient A := ofQuot (Quotient.mk (sqSetoid A) a)

lemma ind {motive : SqQuotient A → Prop} (h : ∀ a : A, motive (mk a)) :
    ∀ q : SqQuotient A, motive q | ⟨q⟩ => Quotient.ind (motive := fun q ↦ motive (ofQuot q)) h q

@[simp, grind =] lemma mk_eq_mk_iff {a b : A} : mk a = mk b ↔ a ^ 2 = b ^ 2 := by
  change ofQuot (Quotient.mk (sqSetoid A) a) = ofQuot (Quotient.mk (sqSetoid A) b) ↔ _
  rw [SqQuotient.ext_iff]; exact Quotient.eq (r := sqSetoid A)

/-- Canonical bijection `SqQuotient A ≃ IdempotentHeyting A` mapping `[a]` to `a ^ 2`. -/
def equiv : SqQuotient A ≃ IdempotentHeyting A where
  toFun q := Quotient.lift (fun a : A ↦ (⟨a ^ 2, sq_idem a⟩ : IdempotentHeyting A))
    (fun _ _ h ↦ IdempotentHeyting.ext h) q.valQuot
  invFun x := mk x.val; left_inv := ind fun a ↦ mk_eq_mk_iff.mpr (sq_idem a)
  right_inv x := IdempotentHeyting.ext x.property

@[simp] private lemma equiv_mk (a : A) : equiv (mk a) = ⟨a ^ 2, sq_idem a⟩ := by rfl

instance instHeytingAlgebra : HeytingAlgebra (SqQuotient A) where
  toPartialOrder := PartialOrder.lift equiv equiv.injective
  top := mk ⊤; le_top := ind fun _ ↦ by change _ ≤ (⊤ : A) ^ 2; rw [top_pow]; exact le_top
  bot := mk ⊥; bot_le := ind fun _ ↦ by change (⊥ : A) ^ 2 ≤ _; rw [sq, bot_mul]; exact bot_le
  sup q₁ q₂ := mk ((equiv q₁).val ⊔ (equiv q₂).val)
  le_sup_left := ind fun a ↦ ind fun b ↦ by
    change a ^ 2 ≤ (a ^ 2 ⊔ b ^ 2) ^ 2; rw [sup_sq_eq_sq_sup_sq, sq_idem]; exact le_sup_left
  le_sup_right := ind fun a ↦ ind fun b ↦ by
    change b ^ 2 ≤ (a ^ 2 ⊔ b ^ 2) ^ 2; simp [sup_sq_eq_sq_sup_sq]
  sup_le := ind fun a ↦ ind fun b ↦ ind fun c h₁ h₂ ↦ by
    change (a ^ 2 ⊔ b ^ 2) ^ 2 ≤ c ^ 2; simpa [sup_sq_eq_sq_sup_sq] using sup_le h₁ h₂
  inf q₁ q₂ := mk ((equiv q₁).val * (equiv q₂).val)
  inf_le_left := ind fun a ↦ ind fun b ↦ by
    change (a ^ 2 * b ^ 2) ^ 2 ≤ a ^ 2; rw [mul_pow, sq_idem]; exact mul_le_left _ _
  inf_le_right := ind fun a ↦ ind fun b ↦ by
    change (a ^ 2 * b ^ 2) ^ 2 ≤ b ^ 2; rw [mul_pow, sq_idem, sq_idem]; exact mul_le_right _ _
  le_inf := ind fun a ↦ ind fun b ↦ ind fun c h₁ h₂ ↦ by
    change a ^ 2 ≤ (b ^ 2 * c ^ 2) ^ 2; rw [mul_pow, sq_idem, sq_idem]
    exact (sq_idem a).symm.le.trans (sq (a ^ 2) ▸ ResiduatedLattice.mul_mono h₁ h₂)
  himp q₁ q₂ := mk ((equiv q₁).val ⇨ (equiv q₂).val)
  le_himp_iff := ind fun c ↦ ind fun a ↦ ind fun b ↦ by
    change c ^ 2 ≤ (a ^ 2 ⇨ b ^ 2) ^ 2 ↔ (c ^ 2 * a ^ 2) ^ 2 ≤ b ^ 2
    rw [mul_pow, sq_idem, sq_idem]
    exact ⟨fun h ↦ mul_comm (a ^ 2) (c ^ 2) ▸
        CommResiduatedLattice.mul_le_iff_le_himp.mpr (h.trans (sq_le_self _)),
      fun h ↦ (sq_idem c).symm ▸ pow_mono
        (CommResiduatedLattice.mul_le_iff_le_himp.mp (mul_comm (c ^ 2) (a ^ 2) ▸ h)) 2⟩
  compl q := mk (sneg (equiv q).val)
  himp_bot := ind fun a ↦ mk_eq_mk_iff.mpr (by simp [sq (⊥ : A), sneg_eq_himp_bot])

@[simp, grind =] lemma mk_le_mk_iff {a b : A} : mk a ≤ mk b ↔ a ^ 2 ≤ b ^ 2 := by rfl

@[simp, grind =] lemma mk_top : mk (⊤ : A) = ⊤ := by rfl

@[simp, grind =] lemma mk_bot : mk (⊥ : A) = ⊥ := by rfl

@[simp, grind =] lemma mk_sup (a b : A) : mk (a ⊔ b) = mk a ⊔ mk b :=
  mk_eq_mk_iff.mpr (by simp [sup_sq_eq_sq_sup_sq])

@[simp, grind =] lemma mk_inf (a b : A) : mk (a ⊓ b) = mk a ⊓ mk b :=
  mk_eq_mk_iff.mpr (by simp [inf_sq_eq_sq_mul_sq, mul_pow])

@[simp, grind =] lemma mk_mul (a b : A) : mk (a * b) = mk a ⊓ mk b := by
  rw [← mk_inf, mk_eq_mk_iff, mul_sq_eq_inf_sq]

@[simp, grind =] lemma mk_nimp (a b : A) : mk (nimp a b) = mk a ⇨ mk b :=
  mk_eq_mk_iff.mpr (by simp [nimp_sq_eq_sq_himp_sq])

@[simp, grind =] lemma mk_wneg (a : A) : mk (wneg a) = (mk a)ᶜ :=
  mk_eq_mk_iff.mpr (by simp [wneg_eq, ← sneg_eq_himp_bot])
end API
end SqQuotient
/-- Canonical order (and Heyting) isomorphism `SqQuotient A ≃o IdempotentHeyting A`. -/
def sqQuotientOrderIso (A : Type*) [NelsonLattice A] : SqQuotient A ≃o IdempotentHeyting A :=
  { SqQuotient.equiv with map_rel_iff' := by intro _ _; rfl }

section FilterAndReconstruction
variable {A : Type*} [NelsonLattice A]
@[simp, grind =] lemma sqQuotientOrderIso_mk (a : A) :
    sqQuotientOrderIso A (SqQuotient.mk a) = ⟨a ^ 2, sq_idem a⟩ := by rfl

@[simp, grind =] lemma sqQuotientOrderIso_symm_apply (x : IdempotentHeyting A) :
    (sqQuotientOrderIso A).symm x = SqQuotient.mk x.val := by rfl

private lemma setOf_exists_sup_sneg_sq_eq :
    {x : IdempotentHeyting A | ∃ a : A, x.val = (a ⊔ sneg a) ^ 2} =
      {x : IdempotentHeyting A | ∃ b : A, x.val = b ^ 2 ∧ sneg b ≤ b} := by
  ext x; exact ⟨fun ⟨a, ha⟩ ↦ ⟨a ⊔ sneg a, ha,
      by rw [sneg_sup, sneg_sneg]; exact inf_le_right.trans le_sup_left⟩,
    fun ⟨b, hb, hle⟩ ↦ ⟨b, by rw [sup_eq_left.mpr hle, hb]⟩⟩

variable (A) in
/-- Canonical order filter $F^*$ on `IdempotentHeyting A` of elements `(a ⊔ sneg a) ^ 2`. -/
def canonicalFilter : PFilter (IdempotentHeyting A) :=
  (IsPFilter.of_def (F := {x : IdempotentHeyting A | ∃ a : A, x.val = (a ⊔ sneg a) ^ 2})
    ⟨⊤, ⊤, by simp⟩
    (fun x hx y hy ↦ by
      rw [setOf_exists_sup_sneg_sq_eq] at hx hy
      rcases hx with ⟨b₁, hb₁, hle₁⟩; rcases hy with ⟨b₂, hb₂, hle₂⟩
      refine ⟨x ⊓ y, ?_, inf_le_left, inf_le_right⟩; rw [setOf_exists_sup_sneg_sq_eq]
      refine ⟨b₁ ⊓ b₂, by rw [IdempotentHeyting.val_inf, hb₁, hb₂, inf_sq_eq_sq_mul_sq], ?_⟩
      rw [sneg_le_self_iff_sneg_sq_eq_bot] at hle₁ hle₂ ⊢
      rw [sneg_inf, sup_sq_eq_sq_sup_sq, hle₁, hle₂, sup_idem])
    (fun {x y} hxy hx ↦ by
      rw [setOf_exists_sup_sneg_sq_eq] at hx ⊢; rcases hx with ⟨b, hb, hle⟩
      have hle' : x.val ≤ y.val := IdempotentHeyting.le_def.mp hxy
      refine ⟨b ⊔ y.val, by
        rw [sup_sq_eq_sq_sup_sq, ← hb, y.property, sup_eq_right.mpr hle'], ?_⟩
      rw [sneg_le_self_iff_sneg_sq_eq_bot] at hle ⊢
      rw [sneg_sup, inf_sq_eq_sq_mul_sq, hle, bot_mul])).toPFilter

@[simp, grind =] lemma mem_canonicalFilter_iff {x : IdempotentHeyting A} :
    x ∈ canonicalFilter A ↔ ∃ a : A, x.val = (a ⊔ sneg a) ^ 2 := by rfl

theorem setOf_mem_canonicalFilter_eq :
    (canonicalFilter A : Set (IdempotentHeyting A)) =
      {x : IdempotentHeyting A | ∃ b : A, x.val = b ^ 2 ∧ sneg b ≤ b} := by
  ext x; exact mem_canonicalFilter_iff.trans (Set.ext_iff.mp setOf_exists_sup_sneg_sq_eq x)

theorem compl_eq_bot_mem_canonicalFilter {x : IdempotentHeyting A} (hx : xᶜ = ⊥) :
    x ∈ canonicalFilter A := by
  have hbot : (sneg x.val) ^ 2 = ⊥ := by
    simpa [IdempotentHeyting.val_compl, IdempotentHeyting.val_bot] using
      congr_arg IdempotentHeyting.val hx
  change x ∈ (canonicalFilter A : Set (IdempotentHeyting A)); rw [setOf_mem_canonicalFilter_eq]
  exact ⟨x.val, x.property.symm, sneg_le_self_iff_sneg_sq_eq_bot.mpr hbot⟩

variable (A) in
/-- Canonical order filter $F^\equiv$ on `SqQuotient A` transported from `canonicalFilter A`. -/
def quotientFilter : PFilter (SqQuotient A) :=
  PFilter.mapOrderIso (sqQuotientOrderIso A).symm (canonicalFilter A)

lemma mem_quotientFilter_mk_iff {z : A} :
    SqQuotient.mk z ∈ quotientFilter A ↔ ∃ b : A, z ^ 2 = b ^ 2 ∧ sneg b ≤ b := by
  rw [quotientFilter, PFilter.mem_mapOrderIso_apply, OrderIso.symm_symm, sqQuotientOrderIso_mk]
  change (⟨z ^ 2, sq_idem z⟩ : IdempotentHeyting A) ∈ (canonicalFilter A : Set _) ↔ _
  rw [setOf_mem_canonicalFilter_eq]; rfl

/-- Sendlewski's element reconstruction theorem: if `(a ⊓ b) ^ 2 = ⊥` and `a ^ 2 ⊔ b ^ 2` lies in
an order filter `F ≤ canonicalFilter A`, there exists `c : A` with `c ^ 2 = a ^ 2` and
`(sneg c) ^ 2 = b ^ 2`. -/
theorem exists_sq_eq_and_sneg_sq_eq {F : PFilter (IdempotentHeyting A)}
    (hF : F ≤ canonicalFilter A) {a b : A} (hab : (a ⊓ b) ^ 2 = ⊥)
    (hmem : (⟨a ^ 2 ⊔ b ^ 2, by rw [sup_sq_eq_sq_sup_sq, sq_idem, sq_idem]⟩ :
      IdempotentHeyting A) ∈ F) : ∃ c : A, c ^ 2 = a ^ 2 ∧ (sneg c) ^ 2 = b ^ 2 := by
  have hcan : (⟨a ^ 2 ⊔ b ^ 2, _⟩ : IdempotentHeyting A) ∈ (canonicalFilter A : Set _) := hF hmem
  rw [setOf_mem_canonicalFilter_eq] at hcan; rcases hcan with ⟨u, hu, hule⟩
  have husneg : (sneg u) ^ 2 = ⊥ := sneg_le_self_iff_sneg_sq_eq_bot.mp hule
  refine ⟨(a ^ 2 ⊔ sneg u) ⊓ sneg (b ^ 2), ?_, ?_⟩
  · rw [inf_sq_eq_sq_mul_sq, sup_sq_eq_sq_sup_sq, sq_idem, husneg, sup_bot_eq]
    refine le_antisymm (mul_le_left _ _) ?_
    have ha_le : a ^ 2 ≤ (sneg (b ^ 2)) ^ 2 := sq_le_sq_of_sq_le
      (le_sneg_iff.mpr (mul_comm (b ^ 2) _ ▸ inf_sq_eq_sq_mul_sq a b ▸ hab))
    exact (by rw [← sq, sq_idem] : a ^ 2 = a ^ 2 * a ^ 2).le.trans
      (ResiduatedLattice.mul_mono le_rfl ha_le)
  · rw [sneg_inf, sneg_sup, sneg_sneg, sneg_sneg, sup_sq_eq_sq_sup_sq, inf_sq_eq_sq_mul_sq,
      sq_idem, ← hu, ResiduatedLattice.mul_sup]
    have h1 : (sneg (a ^ 2)) ^ 2 * a ^ 2 = ⊥ := le_bot_iff.mp
      ((ResiduatedLattice.mul_mono (sq_le_self _) le_rfl).trans (sneg_mul_self (a ^ 2)).le)
    rw [h1, bot_sup_eq, sup_eq_right.mpr (mul_le_right _ _)]

theorem existsUnique_sq_eq_and_sneg_sq_eq {a b : A} (hab : (a ⊓ b) ^ 2 = ⊥)
    (hmem : (⟨a ^ 2 ⊔ b ^ 2, by rw [sup_sq_eq_sq_sup_sq, sq_idem, sq_idem]⟩ :
      IdempotentHeyting A) ∈ canonicalFilter A) :
    ∃! c : A, c ^ 2 = a ^ 2 ∧ (sneg c) ^ 2 = b ^ 2 :=
  let ⟨c, hc₁, hc₂⟩ := exists_sq_eq_and_sneg_sq_eq le_rfl hab hmem
  ⟨c, ⟨hc₁, hc₂⟩, fun _ ⟨hd₁, hd₂⟩ ↦
    eq_of_sq_eq_of_sneg_sq_eq (hd₁.trans hc₁.symm) (hd₂.trans hc₂.symm)⟩
end FilterAndReconstruction
/-- Construct a `NelsonLattice` directly from a `BooleanAlgebra` with `* := ⊓` and `1 := ⊤`. -/
@[instance_reducible]
def ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] : NelsonLattice B :=
  let instFL : FLewAlgebra B :=
    { one := ⊤, mul := fun a b ↦ a ⊓ b, mul_assoc := inf_assoc, one_mul := top_inf_eq,
      mul_one := inf_top_eq, mul_comm := inf_comm, one_eq_top := rfl,
      mul_le_iff_le_himp := @fun a b c ↦ by
        change a ⊓ b ≤ c ↔ b ≤ a ⇨ c; rw [inf_comm, le_himp_iff] }
  { instFL with
    sneg_sneg := fun a ↦ by change (a ⇨ ⊥) ⇨ ⊥ = a; simp
    nelson_ax := fun a b ↦ by
      have hsq : ∀ x : B, @HPow.hPow B ℕ B (@instHPow B ℕ instFL.toMonoid.toPow) x 2 = x :=
        fun x ↦ by rw [@sq B instFL.toMonoid]; exact inf_idem x
      rw [hsq, hsq]; change ((a ⇨ b) ⊓ ((b ⇨ ⊥) ⇨ (a ⇨ ⊥))) ⇨ (a ⇨ b) = ⊤; simp }
end NelsonLattice
/-- Type wrapper endowing any `BooleanAlgebra B` with its canonical `NelsonLattice` instance. -/
structure AsNelson (B : Type*) where
  /-- Underlying element of `B`. -/ val : B
namespace AsNelson
@[ext] lemma ext {B : Type*} {x y : AsNelson B} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Canonical bijection `AsNelson B ≃ B`. -/
def equiv (B : Type*) : AsNelson B ≃ B := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

instance instNontrivial {B : Type*} [Nontrivial B] : Nontrivial (AsNelson B) :=
  (equiv B).nontrivial

instance instFLewAlgebra {B : Type*} [BooleanAlgebra B] : FLewAlgebra (AsNelson B) where
  toPartialOrder := PartialOrder.lift val fun _ _ ↦ ext
  sup x y := ⟨x.val ⊔ y.val⟩; inf x y := ⟨x.val ⊓ y.val⟩
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val); sup_le _ _ _ := sup_le
  inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
  inf_le_right x y := inf_le_right (a := x.val) (b := y.val); le_inf _ _ _ := le_inf
  top := ⟨⊤⟩; le_top _ := le_top; bot := ⟨⊥⟩; bot_le _ := bot_le
  one := ⟨⊤⟩; mul x y := ⟨x.val ⊓ y.val⟩; himp x y := ⟨x.val ⇨ y.val⟩
  mul_assoc _ _ _ := ext (inf_assoc _ _ _)
  one_mul x := ext (top_inf_eq x.val); mul_one x := ext (inf_top_eq x.val)
  mul_comm x y := ext (inf_comm x.val y.val); one_eq_top := rfl
  mul_le_iff_le_himp := @fun x y z ↦ by
    change x.val ⊓ y.val ≤ z.val ↔ y.val ≤ x.val ⇨ z.val; rw [inf_comm, le_himp_iff]

@[simp, grind =] lemma sq_eq_self {B : Type*} [BooleanAlgebra B] (x : AsNelson B) :
    x ^ 2 = x := ext (by rw [sq]; exact inf_idem x.val)

instance instNelsonLattice {B : Type*} [BooleanAlgebra B] : NelsonLattice (AsNelson B) where
  sneg_sneg x := ext (by change (x.val ⇨ ⊥) ⇨ ⊥ = x.val; simp)
  nelson_ax x y := ext (by
    rw [sq_eq_self, sq_eq_self]
    change ((x.val ⇨ y.val) ⊓ ((y.val ⇨ ⊥) ⇨ (x.val ⇨ ⊥))) ⇨ (x.val ⇨ y.val) = ⊤; simp)

theorem isProper_canonicalFilter {B : Type*} [BooleanAlgebra B] [Nontrivial B] :
    (NelsonLattice.canonicalFilter (AsNelson B)).IsProper := by
  rw [PFilter.isProper_iff_bot_notMem, NelsonLattice.mem_canonicalFilter_iff]
  rintro ⟨a, ha⟩; rw [NelsonLattice.IdempotentHeyting.val_bot, sq_eq_self] at ha
  have hval : (⊥ : B) = a.val ⊔ (a.val ⇨ ⊥) := congr_arg val ha; simp at hval
end AsNelson
/-- Three-element Łukasiewicz–Nelson chain (`bot < mid < top`) witnessing non-idempotent
multiplication and Kleene fixed points. -/
inductive NelsonThree : Type
  /-- Bottom element `0`. -/ | bot
  /-- Middle fixed-point element `1`. -/ | mid
  /-- Top element `2`. -/ | top
  deriving DecidableEq
namespace NelsonThree
instance instNontrivial : Nontrivial NelsonThree := ⟨⟨bot, top, by decide⟩⟩

instance instFLewAlgebra : FLewAlgebra NelsonThree where
  toPartialOrder := PartialOrder.lift (fun | bot => 0 | mid => 1 | top => 2)
    (by rintro ⟨⟩ ⟨⟩ h <;> simp_all)
  sup a b := match a, b with
    | top, _ | _, top => top | mid, _ | _, mid => mid | bot, bot => bot
  inf a b := match a, b with
    | bot, _ | _, bot => bot | mid, _ | _, mid => mid | top, top => top
  top := top; bot := bot; one := top
  mul a b := match a, b with | top, x | x, top => x | _, _ => bot
  himp a b := match a, b with
    | bot, _ | _, top => top | mid, mid => top | mid, bot => mid | top, x => x
  npow n x := Nat.rec top (fun _ acc ↦ match acc, x with | top, y | y, top => y | _, _ => bot) n
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide
  le_top a := by cases a <;> decide
  bot_le a := by cases a <;> decide
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_le_iff_le_himp {a b c} := by cases a <;> cases b <;> cases c <;> decide
  one_eq_top := rfl

private lemma himp_bot_eq (a : NelsonThree) :
    a ⇨ ⊥ = match a with | bot => top | mid => mid | top => bot := by cases a <;> rfl

private lemma himp_eq (a b : NelsonThree) : a ⇨ b = match a, b with
  | bot, _ | _, top => top | mid, mid => top | mid, bot => mid | top, x => x := by rfl

private lemma mul_eq (a b : NelsonThree) :
    a * b = match a, b with | top, x | x, top => x | _, _ => bot := by rfl

private lemma sup_eq (a b : NelsonThree) : a ⊔ b = match a, b with
  | top, _ | _, top => top | mid, _ | _, mid => mid | bot, bot => bot := by rfl

private lemma inf_eq (a b : NelsonThree) : a ⊓ b = match a, b with
  | bot, _ | _, bot => bot | mid, _ | _, mid => mid | top, top => top := by rfl

private lemma top_eq : (⊤ : NelsonThree) = top := by rfl

instance instNelsonLattice : NelsonLattice NelsonThree where
  sneg_sneg a := by
    rw [FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot, himp_bot_eq, himp_bot_eq]
    cases a <;> rfl
  nelson_ax a b := by
    rw [sq, sq, FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot]
    cases a <;> cases b <;> simp [mul_eq, himp_eq, inf_eq, top_eq]

theorem exists_sq_ne_self : ∃ a : NelsonThree, a ^ 2 ≠ a ∧ a ⊔ FLewAlgebra.sneg a ≠ ⊤ :=
  ⟨mid, (fun h ↦ by rw [sq, mul_eq] at h; cases h),
    (fun h ↦ by rw [FLewAlgebra.sneg_eq_himp_bot, himp_bot_eq, sup_eq, top_eq] at h; cases h)⟩
end NelsonThree
end Order
