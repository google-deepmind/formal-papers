module

public import PaperLib.RingTheory.RotaBaxter.SubsetMonomial
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Free Commutative Triassociative Algebras and Normal-Form Monomials

This module constructs the normal-form monomial basis `RotaBaxter.ComTriMonomial X` and the
universal free commutative triassociative $R$-algebra `RotaBaxter.FreeComTriAlgebra R X` over any
commutative semiring $R$ and generator type $X$ (following Loday–Vallette, *Algebraic Operads*,
2012, and Chapoton, 2001), proves its universal adjunction `RotaBaxter.FreeComTriAlgebra.lift`,
establishes basis separation of `RotaBaxter.ComTriAlgebra.subsetMonomial` along injective generator
tuples and dyadic $\bullet$-powers of any single generator, and gives concrete non-vacuity
witnesses on `RotaBaxter.FreeComTriAlgebra ℤ (Fin 2)`, all under standard Lean axioms.

## Main declarations

- `RotaBaxter.ComTriMonomial`, `RotaBaxter.ComTriMonomial.ofGen`,
  `RotaBaxter.ComTriMonomial.star`, `RotaBaxter.ComTriMonomial.bullet`: normal-form commutative
  triassociative monomials $(H, T)$ with nonempty head multiset $H \neq 0$, emptiness/infinitude
  instances, and all six `ComTriAs` laws.
- `RotaBaxter.FreeComTriAlgebra`, `RotaBaxter.FreeComTriAlgebra.single`,
  `RotaBaxter.FreeComTriAlgebra.coord`, `RotaBaxter.FreeComTriAlgebra.ι`,
  `RotaBaxter.FreeComTriAlgebra.comTriAlgebra`, `RotaBaxter.FreeComTriAlgebra.lift`: free
  commutative triassociative $R$-algebra on $X$, coordinate functionals, generator inclusion, and
  universal equivalence `(X → A) ≃ ComTriHom (FreeComTriAlgebra.comTriAlgebra R X) C`.
- `RotaBaxter.FreeComTriAlgebra.genSubsetMonomial`, `RotaBaxter.FreeComTriAlgebra.subsetMonomial_ι`,
  `RotaBaxter.FreeComTriAlgebra.genSubsetMonomial_injective`,
  `RotaBaxter.FreeComTriAlgebra.dyadicGen`, `RotaBaxter.FreeComTriAlgebra.dyadicSubsetMonomial`,
  `RotaBaxter.FreeComTriAlgebra.subsetMonomial_dyadicGen`,
  `RotaBaxter.FreeComTriAlgebra.dyadicSubsetMonomial_injective`: basis evaluation and injectivity
  of `subsetMonomial` along injective generator tuples and dyadic $\bullet$-powers.
- `RotaBaxter.FreeComTriAlgebra.star_ι_ne_swap`,
  `RotaBaxter.FreeComTriAlgebra.star_ι_ne_bullet_ι_of_nontrivial`,
  `RotaBaxter.FreeComTriAlgebra.star_ι_zero_one_ne_one_zero`,
  `RotaBaxter.FreeComTriAlgebra.star_ι_ne_bullet_ι`: non-vacuity separation over nontrivial
  commutative semirings and concrete witnesses on `FreeComTriAlgebra ℤ (Fin 2)`.

## References

* Hassan Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*,
  arXiv:2512.19322 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace RotaBaxter

private lemma multiset_add_ne_zero_left {α : Type*} {s₁ s₂ : Multiset α} (h₁ : s₁ ≠ 0) :
    s₁ + s₂ ≠ 0 := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h₁
  exact fun h ↦ Multiset.notMem_zero x (h ▸ Multiset.mem_add.mpr (Or.inl hx))

/-! ### 1. Normal-form commutative triassociative monomials -/

/-- A normal-form commutative triassociative monomial over a generator type `X`, consisting of a
nonempty finite `head` multiset (representing a commutative $\bullet$-cluster) and a finite `tail`
multiset (representing right-multiplied $\ast$-factors). -/
@[ext]
structure ComTriMonomial (X : Type*) where
  /-- Nonempty head multiset of $\bullet$-factors. -/
  head : Multiset X
  /-- Tail multiset of right $\ast$-factors. -/
  tail : Multiset X
  /-- Nonemptiness of the head multiset. -/
  head_ne_zero : head ≠ 0

namespace ComTriMonomial

variable {X : Type*}

/-- When $X$ is empty, `ComTriMonomial X` is empty because every monomial has a nonempty head. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (ComTriMonomial X) :=
  ⟨fun m ↦ by obtain ⟨x, _⟩ := Multiset.exists_mem_of_ne_zero m.head_ne_zero; exact isEmptyElim x⟩

/-- When $X$ is nonempty, `ComTriMonomial X` is infinite via pure $\bullet$-powers of a single
generator. -/
instance instInfinite [Nonempty X] : Infinite (ComTriMonomial X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨Multiset.replicate (n + 1) x₀, 0,
      by intro h; have hc := congrArg Multiset.card h; simp at hc⟩ : ComTriMonomial X))
    fun a b h ↦ ?_
  have hc := congrArg (fun m : ComTriMonomial X ↦ Multiset.card m.head) h
  simp only [Multiset.card_replicate] at hc; omega

/-- Atomic normal-form monomial $(\{x\}, 0)$ associated to a generator $x \in X$. -/
def ofGen (x : X) : ComTriMonomial X := ⟨{x}, 0, Multiset.singleton_ne_zero x⟩

theorem ofGen_def (x : X) : ofGen x = ⟨{x}, 0, Multiset.singleton_ne_zero x⟩ := by rfl

@[simp, grind =] theorem ofGen_head (x : X) : (ofGen x).head = {x} := by rfl

@[simp, grind =] theorem ofGen_tail (x : X) : (ofGen x).tail = 0 := by rfl

/-- The generator inclusion `ComTriMonomial.ofGen` is injective. -/
theorem ofGen_injective : Function.Injective (@ofGen X) :=
  fun _ _ h ↦ Multiset.singleton_inj.mp (congrArg head h)

/-- Perm multiplication $(H_1, T_1) \ast (H_2, T_2) = (H_1, T_1 + H_2 + T_2)$ on normal-form
monomials. -/
def star (m₁ m₂ : ComTriMonomial X) : ComTriMonomial X :=
  ⟨m₁.head, m₁.tail + m₂.head + m₂.tail, m₁.head_ne_zero⟩

theorem star_def (m₁ m₂ : ComTriMonomial X) :
    m₁.star m₂ = ⟨m₁.head, m₁.tail + m₂.head + m₂.tail, m₁.head_ne_zero⟩ := by rfl

@[simp, grind =] theorem star_head (m₁ m₂ : ComTriMonomial X) : (m₁.star m₂).head = m₁.head := by
  rfl

@[simp, grind =] theorem star_tail (m₁ m₂ : ComTriMonomial X) :
    (m₁.star m₂).tail = m₁.tail + m₂.head + m₂.tail := by rfl

/-- Commutative associative multiplication $(H_1, T_1) \bullet (H_2, T_2) =
(H_1 + H_2, T_1 + T_2)$ on normal-form monomials. -/
def bullet (m₁ m₂ : ComTriMonomial X) : ComTriMonomial X :=
  ⟨m₁.head + m₂.head, m₁.tail + m₂.tail, by
    intro h; have hc := congrArg Multiset.card h; simp [m₁.head_ne_zero] at hc⟩

theorem bullet_def (m₁ m₂ : ComTriMonomial X) :
    m₁.bullet m₂ = ⟨m₁.head + m₂.head, m₁.tail + m₂.tail, by
      intro h; have hc := congrArg Multiset.card h; simp [m₁.head_ne_zero] at hc⟩ := by rfl

@[simp, grind =] theorem bullet_head (m₁ m₂ : ComTriMonomial X) :
    (m₁.bullet m₂).head = m₁.head + m₂.head := by rfl

@[simp, grind =] theorem bullet_tail (m₁ m₂ : ComTriMonomial X) :
    (m₁.bullet m₂).tail = m₁.tail + m₂.tail := by rfl

/-- Associativity $(m_1 \ast m_2) \ast m_3 = m_1 \ast (m_2 \ast m_3)$ on `ComTriMonomial X`. -/
theorem star_star (m₁ m₂ m₃ : ComTriMonomial X) :
    (m₁.star m₂).star m₃ = m₁.star (m₂.star m₃) := by
  ext <;> simp only [star_head, star_tail, add_assoc]

/-- Right-commutativity $m_1 \ast (m_2 \ast m_3) = m_1 \ast (m_3 \ast m_2)$ on
`ComTriMonomial X`. -/
theorem star_right_comm (m₁ m₂ m₃ : ComTriMonomial X) :
    m₁.star (m₂.star m₃) = m₁.star (m₃.star m₂) := by
  ext; · rfl
  · simp only [star_head, star_tail]; abel

/-- Commutativity $m_1 \bullet m_2 = m_2 \bullet m_1$ on `ComTriMonomial X`. -/
theorem bullet_comm (m₁ m₂ : ComTriMonomial X) : m₁.bullet m₂ = m₂.bullet m₁ := by
  ext <;> simp only [bullet_head, bullet_tail, add_comm]

/-- Associativity $(m_1 \bullet m_2) \bullet m_3 = m_1 \bullet (m_2 \bullet m_3)$ on
`ComTriMonomial X`. -/
theorem bullet_assoc (m₁ m₂ m₃ : ComTriMonomial X) :
    (m₁.bullet m₂).bullet m₃ = m₁.bullet (m₂.bullet m₃) := by
  ext <;> simp only [bullet_head, bullet_tail, add_assoc]

/-- Right absorption $m_1 \ast (m_2 \bullet m_3) = m_1 \ast (m_2 \ast m_3)$ on
`ComTriMonomial X`. -/
theorem star_bullet (m₁ m₂ m₃ : ComTriMonomial X) :
    m₁.star (m₂.bullet m₃) = m₁.star (m₂.star m₃) := by
  ext; · rfl
  · simp only [star_head, star_tail, bullet_head, bullet_tail]; abel

/-- Mixed associativity $(m_1 \bullet m_2) \ast m_3 = m_1 \bullet (m_2 \ast m_3)$ on
`ComTriMonomial X`. -/
theorem bullet_star (m₁ m₂ m₃ : ComTriMonomial X) :
    (m₁.bullet m₂).star m₃ = m₁.bullet (m₂.star m₃) := by
  ext <;> simp only [star_head, bullet_head, star_tail, bullet_tail, add_assoc]

end ComTriMonomial

/-! ### 2. Free commutative triassociative algebra and universal property -/

/-- The free commutative triassociative $R$-algebra on a generator type `X`, realized as finitely
supported $R$-linear combinations of normal-form monomials `ComTriMonomial X`. -/
@[expose]
def FreeComTriAlgebra (R X : Type*) [CommSemiring R] : Type _ :=
  ComTriMonomial X →₀ R

namespace FreeComTriAlgebra

section CommSemiring

variable {R X : Type*} [CommSemiring R]

/-- Additive commutative monoid structure on `FreeComTriAlgebra R X`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (FreeComTriAlgebra R X) :=
  inferInstanceAs (AddCommMonoid (ComTriMonomial X →₀ R))

/-- $R$-module structure on `FreeComTriAlgebra R X`. -/
noncomputable instance instModule : Module R (FreeComTriAlgebra R X) :=
  inferInstanceAs (Module R (ComTriMonomial X →₀ R))

/-- Basis element $r \cdot e_m$ supported on a single normal-form monomial `m : ComTriMonomial X`
with coefficient `r : R`. -/
noncomputable def single (m : ComTriMonomial X) (r : R) : FreeComTriAlgebra R X :=
  Finsupp.single m r

variable (R) in
/-- $R$-linear inclusion $r \mapsto r \cdot e_m$ at a monomial `m : ComTriMonomial X`. -/
noncomputable def lsingle (m : ComTriMonomial X) : R →ₗ[R] FreeComTriAlgebra R X :=
  Finsupp.lsingle m

@[simp, grind =] theorem lsingle_apply (m : ComTriMonomial X) (r : R) :
    lsingle R m r = single m r := by rfl

@[simp, grind =] theorem single_zero (m : ComTriMonomial X) : single m (0 : R) = 0 :=
  Finsupp.single_zero m

theorem single_add (m : ComTriMonomial X) (r₁ r₂ : R) :
    single m (r₁ + r₂) = single m r₁ + single m r₂ := Finsupp.single_add m r₁ r₂

theorem smul_single (c : R) (m : ComTriMonomial X) (r : R) :
    c • single m r = single m (c * r) := Finsupp.smul_single' c m r

theorem smul_single_one (r : R) (m : ComTriMonomial X) : r • single m (1 : R) = single m r := by
  rw [smul_single, mul_one]

/-- $R$-linear coordinate functional $\xi_m : \mathrm{FreeComTriAlgebra}(R, X) \to_R R$ extracting
the coefficient of `m : ComTriMonomial X`. -/
noncomputable def coord (m : ComTriMonomial X) : FreeComTriAlgebra R X →ₗ[R] R :=
  FunLike.evalLinearMap R (ComTriMonomial X →₀ R) m

@[simp, grind =] theorem coord_single_same (m : ComTriMonomial X) (r : R) :
    coord m (single m r) = r := Finsupp.single_eq_same

@[simp, grind =] theorem coord_single_of_ne {m m' : ComTriMonomial X} (h : m ≠ m') (r : R) :
    coord m (single m' r) = 0 := Finsupp.single_eq_of_ne h

@[simp, grind =] theorem coord_single_of_ne' {m m' : ComTriMonomial X} (h : m' ≠ m) (r : R) :
    coord m (single m' r) = 0 := Finsupp.single_eq_of_ne' h

/-- Two elements of `FreeComTriAlgebra R X` coincide if all their monomial coordinates agree. -/
theorem ext_coord {u v : FreeComTriAlgebra R X}
    (h : ∀ m : ComTriMonomial X, coord m u = coord m v) : u = v := Finsupp.ext h

/-- Two $R$-linear maps out of `FreeComTriAlgebra R X` coincide if they agree on `single m 1` for
every normal-form monomial `m`. -/
theorem lhom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : FreeComTriAlgebra R X →ₗ[R] M}
    (h : ∀ m : ComTriMonomial X, f (single m 1) = g (single m 1)) : f = g :=
  Finsupp.lhom_ext' fun m ↦ LinearMap.ext_ring (h m)

variable (R) in
/-- Canonical generator embedding $\iota_R : X \to \mathrm{FreeComTriAlgebra}(R, X)$ sending $x$ to
`single (ComTriMonomial.ofGen x) 1`. -/
noncomputable def ι (x : X) : FreeComTriAlgebra R X := single (ComTriMonomial.ofGen x) 1

variable (R) in
theorem ι_def (x : X) : ι R x = single (ComTriMonomial.ofGen x) 1 := by rfl

/-- Over any nontrivial commutative semiring $R$, `FreeComTriAlgebra.ι R` is injective. -/
theorem ι_injective [Nontrivial R] : Function.Injective (ι R (X := X)) := by
  intro x y h; by_contra hxy
  have hc := congrArg (coord (ComTriMonomial.ofGen x)) h
  rw [ι_def, ι_def, coord_single_same,
    coord_single_of_ne (fun hm ↦ hxy (ComTriMonomial.ofGen_injective hm))] at hc
  exact one_ne_zero hc

private noncomputable def bilinearLift
    (op : ComTriMonomial X → ComTriMonomial X → ComTriMonomial X) :
    FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X :=
  Finsupp.lsum R fun m₁ ↦
    LinearMap.toSpanSingleton R (FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X)
      (Finsupp.lsum R fun m₂ ↦ lsingle R (op m₁ m₂))

private lemma bilinearLift_single_single
    (op : ComTriMonomial X → ComTriMonomial X → ComTriMonomial X)
    (m₁ m₂ : ComTriMonomial X) (r₁ r₂ : R) :
    bilinearLift op (single m₁ r₁) (single m₂ r₂) = single (op m₁ m₂) (r₁ * r₂) := by
  let g : FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X :=
    Finsupp.lsum R fun m₂ ↦ lsingle R (op m₁ m₂)
  have h₁ : bilinearLift (R := R) op (single m₁ r₁) = r₁ • g := Finsupp.lsum_single R _ m₁ r₁
  have h₂ : g (single m₂ r₂) = single (op m₁ m₂) r₂ := Finsupp.lsum_single R _ m₂ r₂
  rw [h₁, LinearMap.smul_apply, h₂, smul_single]

private lemma eq_of_single_eq₂ {M : Type*} [AddCommMonoid M] [Module R M]
    (L₁ L₂ : FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X →ₗ[R] M)
    (h : ∀ m₁ m₂ : ComTriMonomial X,
      L₁ (single m₁ 1) (single m₂ 1) = L₂ (single m₁ 1) (single m₂ 1))
    (x y : FreeComTriAlgebra R X) : L₁ x y = L₂ x y := by
  have hL : L₁ = L₂ := lhom_ext fun m₁ ↦ lhom_ext fun m₂ ↦ h m₁ m₂; rw [hL]

private lemma assoc_of_single
    (u₁ v₁ u₂ v₂ : FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X →ₗ[R]
      FreeComTriAlgebra R X)
    (h : ∀ m₁ m₂ m₃ : ComTriMonomial X,
      u₁ (v₁ (single m₁ 1) (single m₂ 1)) (single m₃ 1) =
        u₂ (single m₁ 1) (v₂ (single m₂ 1) (single m₃ 1)))
    (x y z : FreeComTriAlgebra R X) : u₁ (v₁ x y) z = u₂ x (v₂ y z) := by
  have hz : u₁ (v₁ x y) = (u₂ x).comp (v₂ y) := lhom_ext fun m₃ ↦ by
    change ((u₁.flip (single m₃ 1)).comp (v₁ x)) y =
      ((u₂ x).comp (v₂.flip (single m₃ 1))) y
    refine LinearMap.congr_fun (lhom_ext fun m₂ ↦ ?_) y
    change ((u₁.flip (single m₃ 1)).comp (v₁.flip (single m₂ 1))) x =
      (u₂.flip (v₂ (single m₂ 1) (single m₃ 1))) x
    exact LinearMap.congr_fun (lhom_ext fun m₁ ↦ h m₁ m₂ m₃) x
  exact LinearMap.congr_fun hz z

private lemma right_rel_of_single
    (u v₁ v₂ : FreeComTriAlgebra R X →ₗ[R] FreeComTriAlgebra R X →ₗ[R]
      FreeComTriAlgebra R X)
    (h : ∀ m₁ m₂ m₃ : ComTriMonomial X,
      u (single m₁ 1) (v₁ (single m₂ 1) (single m₃ 1)) =
        u (single m₁ 1) (v₂ (single m₂ 1) (single m₃ 1)))
    (x y z : FreeComTriAlgebra R X) : u x (v₁ y z) = u x (v₂ y z) := by
  have hz : (u x).comp (v₁ y) = (u x).comp (v₂ y) := lhom_ext fun m₃ ↦ by
    change ((u x).comp (v₁.flip (single m₃ 1))) y = ((u x).comp (v₂.flip (single m₃ 1))) y
    refine LinearMap.congr_fun (lhom_ext fun m₂ ↦ ?_) y
    change (u.flip (v₁ (single m₂ 1) (single m₃ 1))) x =
      (u.flip (v₂ (single m₂ 1) (single m₃ 1))) x
    exact LinearMap.congr_fun (lhom_ext fun m₁ ↦ h m₁ m₂ m₃) x
  exact LinearMap.congr_fun hz z

variable (R X) in
private lemma isComTriPair_free :
    IsComTriPair (bilinearLift (R := R) (@ComTriMonomial.star X))
      (bilinearLift (R := R) (@ComTriMonomial.bullet X)) := by
  let s := bilinearLift (R := R) (@ComTriMonomial.star X)
  let b := bilinearLift (R := R) (@ComTriMonomial.bullet X)
  rw [isComTriPair_iff]
  refine ⟨assoc_of_single s s s s fun m₁ m₂ m₃ ↦ ?_,
    right_rel_of_single s s s.flip fun m₁ m₂ m₃ ↦ ?_,
    eq_of_single_eq₂ b b.flip fun m₁ m₂ ↦ ?_,
    assoc_of_single b b b b fun m₁ m₂ m₃ ↦ ?_,
    right_rel_of_single s b s fun m₁ m₂ m₃ ↦ ?_,
    assoc_of_single s b b s fun m₁ m₂ m₃ ↦ ?_⟩
  · simp only [s, bilinearLift_single_single, mul_one, ComTriMonomial.star_star]
  · simp only [s, LinearMap.flip_apply, bilinearLift_single_single, mul_one,
      ComTriMonomial.star_right_comm]
  · simp only [b, LinearMap.flip_apply, bilinearLift_single_single, mul_one,
      ComTriMonomial.bullet_comm]
  · simp only [b, bilinearLift_single_single, mul_one, ComTriMonomial.bullet_assoc]
  · simp only [s, b, bilinearLift_single_single, mul_one, ComTriMonomial.star_bullet]
  · simp only [s, b, bilinearLift_single_single, mul_one, ComTriMonomial.bullet_star]

variable (R X) in
/-- Canonical `ComTriAlgebra` structure on `FreeComTriAlgebra R X`. -/
noncomputable def comTriAlgebra : ComTriAlgebra R (FreeComTriAlgebra R X) :=
  ComTriAlgebra.ofIsComTriPair
    (bilinearLift (R := R) (@ComTriMonomial.star X))
    (bilinearLift (R := R) (@ComTriMonomial.bullet X))
    (isComTriPair_free R X)

@[simp, grind =] theorem star_single_single (m₁ m₂ : ComTriMonomial X) (r₁ r₂ : R) :
    (comTriAlgebra R X).star (single m₁ r₁) (single m₂ r₂) = single (m₁.star m₂) (r₁ * r₂) := by
  rw [show (comTriAlgebra R X).star = bilinearLift (R := R) (@ComTriMonomial.star X) from
    ComTriAlgebra.ofIsComTriPair_star _ _ _, bilinearLift_single_single]

@[simp, grind =] theorem bullet_single_single (m₁ m₂ : ComTriMonomial X) (r₁ r₂ : R) :
    (comTriAlgebra R X).bullet (single m₁ r₁) (single m₂ r₂) = single (m₁.bullet m₂) (r₁ * r₂) := by
  rw [show (comTriAlgebra R X).bullet = bilinearLift (R := R) (@ComTriMonomial.bullet X) from
    ComTriAlgebra.ofIsComTriPair_bullet _ _ _, bilinearLift_single_single]

section UniversalProperty

variable {A : Type*} [AddCommMonoid A] [Module R A] (C : ComTriAlgebra R A)

private def evalMonomial (f : X → A) (m : ComTriMonomial X) : A :=
  C.evalHeadTail (m.head.map f) (m.tail.map f)

private lemma evalMonomial_ofGen (f : X → A) (x : X) :
    evalMonomial C f (ComTriMonomial.ofGen x) = f x := by
  simp only [evalMonomial, ComTriMonomial.ofGen_head, Multiset.map_singleton,
    ComTriMonomial.ofGen_tail, Multiset.map_zero, ComTriAlgebra.evalHeadTail_singleton_zero]

private lemma evalMonomial_star (f : X → A) (m₁ m₂ : ComTriMonomial X) :
    evalMonomial C f (m₁.star m₂) = C.star (evalMonomial C f m₁) (evalMonomial C f m₂) := by
  have hh₂ : m₂.head.map f ≠ 0 := by simpa only [ne_eq, Multiset.map_eq_zero] using m₂.head_ne_zero
  simp only [evalMonomial, C.star_evalHeadTail hh₂, ComTriMonomial.star_head,
    ComTriMonomial.star_tail, Multiset.map_add]

private lemma evalMonomial_bullet (f : X → A) (m₁ m₂ : ComTriMonomial X) :
    evalMonomial C f (m₁.bullet m₂) = C.bullet (evalMonomial C f m₁) (evalMonomial C f m₂) := by
  have hh₁ : m₁.head.map f ≠ 0 := by simpa only [ne_eq, Multiset.map_eq_zero] using m₁.head_ne_zero
  have hh₂ : m₂.head.map f ≠ 0 := by simpa only [ne_eq, Multiset.map_eq_zero] using m₂.head_ne_zero
  simp only [evalMonomial, C.bullet_evalHeadTail hh₁ hh₂, ComTriMonomial.bullet_head,
    ComTriMonomial.bullet_tail, Multiset.map_add]

private noncomputable def liftLinear (f : X → A) : FreeComTriAlgebra R X →ₗ[R] A :=
  Finsupp.lsum R fun m ↦ LinearMap.toSpanSingleton R A (evalMonomial C f m)

private lemma liftLinear_single (f : X → A) (m : ComTriMonomial X) (r : R) :
    liftLinear C f (single m r) = r • evalMonomial C f m := by
  change (Finsupp.lsum R _) (Finsupp.single m r) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

private lemma isComTriHom_liftLinear (f : X → A) :
    IsComTriHom (comTriAlgebra R X).star (comTriAlgebra R X).bullet C.star C.bullet
      (liftLinear C f) := by
  rw [isComTriHom_iff]
  refine ⟨eq_of_single_eq₂ ((comTriAlgebra R X).star.compr₂ (liftLinear C f))
      (C.star.compl₁₂ (liftLinear C f) (liftLinear C f)) fun m₁ m₂ ↦ ?_,
    eq_of_single_eq₂ ((comTriAlgebra R X).bullet.compr₂ (liftLinear C f))
      (C.bullet.compl₁₂ (liftLinear C f) (liftLinear C f)) fun m₁ m₂ ↦ ?_⟩
  · change liftLinear C f ((comTriAlgebra R X).star (single m₁ 1) (single m₂ 1)) =
      C.star (liftLinear C f (single m₁ 1)) (liftLinear C f (single m₂ 1))
    simp only [star_single_single, mul_one, liftLinear_single, one_smul, evalMonomial_star]
  · change liftLinear C f ((comTriAlgebra R X).bullet (single m₁ 1) (single m₂ 1)) =
      C.bullet (liftLinear C f (single m₁ 1)) (liftLinear C f (single m₂ 1))
    simp only [bullet_single_single, mul_one, liftLinear_single, one_smul, evalMonomial_bullet]

private lemma hom_apply_single_one (φ : ComTriHom (comTriAlgebra R X) C) (m : ComTriMonomial X) :
    φ (single m 1) = evalMonomial C (fun x ↦ φ (ι R x)) m := by
  rcases m with ⟨h, t, hh⟩
  have hhead : ∀ (s : Multiset X) (hs : s ≠ 0),
      φ (single ⟨s, 0, hs⟩ 1) = evalMonomial C (fun x ↦ φ (ι R x)) ⟨s, 0, hs⟩ := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => exact absurd rfl hs
    | cons x s' ih =>
      rcases eq_or_ne s' 0 with rfl | hs'
      · exact (evalMonomial_ofGen C (fun x ↦ φ (ι R x)) x).symm
      · have hdecomp : (⟨x ::ₘ s', 0, hs⟩ : ComTriMonomial X) =
            (ComTriMonomial.ofGen x).bullet ⟨s', 0, hs'⟩ := by
          ext <;> simp [Multiset.singleton_add]
        rw [show single ⟨x ::ₘ s', 0, hs⟩ (1 : R) =
            (comTriAlgebra R X).bullet (ι R x) (single ⟨s', 0, hs'⟩ 1) by
            rw [ι_def, bullet_single_single, mul_one, hdecomp],
          φ.map_bullet, ih hs', hdecomp, evalMonomial_bullet, evalMonomial_ofGen]
  induction t using Multiset.induction_on with
  | empty => exact hhead h hh
  | cons y t' ih =>
    have hdecomp : (⟨h, y ::ₘ t', hh⟩ : ComTriMonomial X) =
        (⟨h, t', hh⟩ : ComTriMonomial X).star (ComTriMonomial.ofGen y) := by
      ext; · rfl
      · simp only [ComTriMonomial.star_tail, ComTriMonomial.ofGen_head,
          ComTriMonomial.ofGen_tail, ← Multiset.singleton_add]; abel
    rw [show single ⟨h, y ::ₘ t', hh⟩ (1 : R) =
        (comTriAlgebra R X).star (single ⟨h, t', hh⟩ 1) (ι R y) by
        rw [ι_def, star_single_single, mul_one, hdecomp],
      φ.map_star, ih, hdecomp, evalMonomial_star, evalMonomial_ofGen]

/-- Universal property of `FreeComTriAlgebra R X`: functions `X → A` correspond bijectively to
bundled `ComTriHom` morphisms from `FreeComTriAlgebra.comTriAlgebra R X` into `C`. -/
noncomputable def lift : (X → A) ≃ ComTriHom (comTriAlgebra R X) C where
  toFun f := ComTriHom.ofIsComTriHom (liftLinear C f) (isComTriHom_liftLinear C f)
  invFun φ x := φ (ι R x)
  left_inv f := funext fun x ↦ by
    simp only [ComTriHom.ofIsComTriHom_apply, ι_def, liftLinear_single, one_smul,
      evalMonomial_ofGen]
  right_inv φ := ComTriHom.ext fun u ↦ by
    simp only [ComTriHom.ofIsComTriHom_apply]
    have hlin : (liftLinear C fun x ↦ φ (ι R x)) = φ.toLinearMap :=
      lhom_ext fun m ↦ by
        rw [liftLinear_single, one_smul, ComTriHom.toLinearMap_apply, hom_apply_single_one C φ m]
    exact (LinearMap.congr_fun hlin u).trans (ComTriHom.toLinearMap_apply φ u)

@[simp, grind =] theorem lift_ι (f : X → A) (x : X) : lift C f (ι R x) = f x :=
  congrFun ((lift C).left_inv f) x

@[simp, grind =] theorem lift_symm_apply (φ : ComTriHom (comTriAlgebra R X) C) (x : X) :
    (lift C).symm φ x = φ (ι R x) := by rfl

/-- Two `ComTriHom` morphisms out of `FreeComTriAlgebra R X` coincide if they agree on every
generator `ι R x`. -/
theorem hom_ext {φ ψ : ComTriHom (comTriAlgebra R X) C}
    (h : ∀ x : X, φ (ι R x) = ψ (ι R x)) : φ = ψ :=
  (lift C).symm.injective (funext h)

end UniversalProperty

end CommSemiring

section CommRing

variable {R X : Type*} [CommRing R]

/-- Additive abelian group structure on `FreeComTriAlgebra R X` over a commutative ring $R$. -/
noncomputable instance instAddCommGroup : AddCommGroup (FreeComTriAlgebra R X) :=
  inferInstanceAs (AddCommGroup (ComTriMonomial X →₀ R))

theorem single_neg (m : ComTriMonomial X) (r : R) : single m (-r) = -single m r :=
  Finsupp.single_neg m r

theorem single_sub (m : ComTriMonomial X) (r₁ r₂ : R) :
    single m (r₁ - r₂) = single m r₁ - single m r₂ := Finsupp.single_sub m r₁ r₂

end CommRing

/-! ### 3. Basis evaluation, subset-monomial separation, and non-vacuity -/

section BasisSeparation

variable {R X : Type*} [CommSemiring R]

private lemma finset_val_ne_zero_of_nonempty {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    S.val ≠ 0 := by
  rcases hS with ⟨x, hx⟩; exact Multiset.ne_zero_iff_exists_mem.mpr ⟨x, hx⟩

private lemma finset_map_val_ne_zero_of_nonempty {α β : Type*} {S : Finset α}
    (hS : S.Nonempty) (a : α → β) : S.val.map a ≠ 0 := by
  simpa only [ne_eq, Multiset.map_eq_zero] using finset_val_ne_zero_of_nonempty hS

private lemma sum_map_ne_zero_of_ne_zero {α : Type*} {s : Multiset α} (hs : s ≠ 0)
    {H : α → Multiset X} (hH : ∀ r : α, H r ≠ 0) : (s.map H).sum ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons r _ _ => rw [Multiset.map_cons, Multiset.sum_cons]; exact multiset_add_ne_zero_left (hH r)

private lemma subsetMonomial_pure_head {n : ℕ} (H : Fin n → Multiset X)
    (hH : ∀ r : Fin n, H r ≠ 0) (I : {S : Finset (Fin n) // S.Nonempty}) :
    (comTriAlgebra R X).subsetMonomial I (fun r ↦ single ⟨H r, 0, hH r⟩ 1) =
      single ⟨(I.val.val.map H).sum, ((Finset.univ \ I.val).val.map H).sum,
        sum_map_ne_zero_of_ne_zero (finset_val_ne_zero_of_nonempty I.property) hH⟩ 1 := by
  let a : Fin n → FreeComTriAlgebra R X := fun r ↦ single ⟨H r, 0, hH r⟩ 1
  have hhead : ∀ (s : Multiset (Fin n)) (hs : s ≠ 0),
      (comTriAlgebra R X).evalHeadTail (s.map a) 0 =
        single ⟨(s.map H).sum, 0, sum_map_ne_zero_of_ne_zero hs hH⟩ 1 := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => exact absurd rfl hs
    | cons r s' ih =>
      rcases eq_or_ne s' 0 with rfl | hs'
      · simp only [Multiset.cons_zero, Multiset.map_singleton,
          ComTriAlgebra.evalHeadTail_singleton_zero, a]
        exact congrArg (single · 1) (ComTriMonomial.ext (by simp) rfl)
      · have hma : s'.map a ≠ 0 := by simpa only [ne_eq, Multiset.map_eq_zero] using hs'
        have hsplit : (r ::ₘ s').map a = {a r} + s'.map a := by
          rw [Multiset.map_cons, Multiset.singleton_add]
        rw [hsplit, show (0 : Multiset (FreeComTriAlgebra R X)) = 0 + 0 by rfl,
          ← (comTriAlgebra R X).bullet_evalHeadTail (Multiset.singleton_ne_zero (a r)) hma 0 0,
          (comTriAlgebra R X).evalHeadTail_singleton_zero, ih hs', bullet_single_single, mul_one]
        exact congrArg (single · 1) (ComTriMonomial.ext (by simp) (by simp))
  have hfull : ∀ (t : Multiset (Fin n)),
      (comTriAlgebra R X).evalHeadTail (I.val.val.map a) (t.map a) =
        single ⟨(I.val.val.map H).sum, (t.map H).sum,
          sum_map_ne_zero_of_ne_zero (finset_val_ne_zero_of_nonempty I.property) hH⟩ 1 := by
    intro t; induction t using Multiset.induction_on with
    | empty =>
      simpa only [Multiset.map_zero, Multiset.sum_zero] using
        hhead I.val.val (finset_val_ne_zero_of_nonempty I.property)
    | cons r t' ih =>
      have hsplit : (r ::ₘ t').map a = t'.map a + {a r} + 0 := by
        rw [add_zero, add_comm, Multiset.singleton_add, Multiset.map_cons]
      rw [hsplit,
        ← (comTriAlgebra R X).star_evalHeadTail (Multiset.singleton_ne_zero (a r)) (t'.map a) 0,
        (comTriAlgebra R X).evalHeadTail_singleton_zero, ih, star_single_single, mul_one]
      refine congrArg (single · 1) (ComTriMonomial.ext rfl ?_)
      simp only [ComTriMonomial.star_tail, add_zero, Multiset.map_cons, Multiset.sum_cons]; abel
  rw [ComTriAlgebra.subsetMonomial_apply_evalHeadTail]
  exact hfull (Finset.univ \ I.val).val

/-- Normal-form monomial $(f_\ast I,\, f_\ast(\mathrm{Fin}(n) \setminus I))$ associated to an
embedding `f : Fin n ↪ X` and a nonempty subset `I : {S : Finset (Fin n) // S.Nonempty}`. -/
def genSubsetMonomial {n : ℕ} (f : Fin n ↪ X)
    (I : {S : Finset (Fin n) // S.Nonempty}) : ComTriMonomial X :=
  ⟨I.val.val.map f, (Finset.univ \ I.val).val.map f, finset_map_val_ne_zero_of_nonempty I.property
      f⟩

@[simp, grind =] theorem genSubsetMonomial_head {n : ℕ} (f : Fin n ↪ X)
    (I : {S : Finset (Fin n) // S.Nonempty}) :
    (genSubsetMonomial f I).head = I.val.val.map f := by rfl

@[simp, grind =] theorem genSubsetMonomial_tail {n : ℕ} (f : Fin n ↪ X)
    (I : {S : Finset (Fin n) // S.Nonempty}) :
    (genSubsetMonomial f I).tail = (Finset.univ \ I.val).val.map f := by rfl

private lemma multiset_sum_map_singleton {α β : Type*} (g : α → β) (s : Multiset α) :
    (s.map fun r ↦ ({g r} : Multiset β)).sum = s.map g := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons r t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.singleton_add]

variable (R) in
/-- Evaluating `subsetMonomial I` on `FreeComTriAlgebra R X` at injective generator elements
`fun r ↦ ι R (f r)` yields the single basis element `single (genSubsetMonomial f I) 1`. -/
theorem subsetMonomial_ι {n : ℕ} (f : Fin n ↪ X)
    (I : {S : Finset (Fin n) // S.Nonempty}) :
    (comTriAlgebra R X).subsetMonomial I (fun r ↦ ι R (f r)) =
      single (genSubsetMonomial f I) 1 :=
  (subsetMonomial_pure_head (R := R) (fun r : Fin n ↦ ({f r} : Multiset X))
    (fun r ↦ Multiset.singleton_ne_zero (f r)) I).trans <|
    congrArg (single · 1)
      (ComTriMonomial.ext (multiset_sum_map_singleton _ _) (multiset_sum_map_singleton _ _))

/-- For any injective generator tuple `f : Fin n ↪ X`, `genSubsetMonomial f` is injective on
nonempty subsets of `Fin n`. -/
theorem genSubsetMonomial_injective {n : ℕ} (f : Fin n ↪ X) :
    Function.Injective (genSubsetMonomial f) := by
  intro I₁ I₂ h
  have hh : I₁.val.val.map f = I₂.val.val.map f := congrArg ComTriMonomial.head h
  refine Subtype.ext (Finset.ext fun r ↦ ?_)
  simpa only [Multiset.mem_map_of_injective f.injective, Finset.mem_def] using
    (congrArg (f r ∈ ·) hh).to_iff

private lemma replicate_ne_zero {k : ℕ} (hk : 0 < k) (x₀ : X) :
    Multiset.replicate k x₀ ≠ 0 := fun h ↦ by
  have hc := congrArg Multiset.card h; rw [Multiset.card_replicate, Multiset.card_zero] at hc; omega

variable (R) in
/-- Dyadic $\bullet$-power generator tuple $r \mapsto e_{(2^r \cdot \{x_0\}, 0)}$ in
`FreeComTriAlgebra R X` associated to any single element `x₀ : X`. -/
noncomputable def dyadicGen (x₀ : X) {n : ℕ} (r : Fin n) : FreeComTriAlgebra R X :=
  single ⟨Multiset.replicate (2 ^ r.val) x₀, 0, replicate_ne_zero (Nat.two_pow_pos r.val) x₀⟩ 1

private lemma sum_two_pow_pos_of_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    0 < ∑ r ∈ S, 2 ^ r.val := by
  rcases hS with ⟨r, hr⟩; have h1 := Nat.two_pow_pos r.val
  rw [← Finset.insert_erase hr, Finset.sum_insert (Finset.notMem_erase r S)]; omega

/-- Normal-form monomial $\bigl((\sum_{i \in I} 2^i) \cdot \{x_0\},\,
(\sum_{j \notin I} 2^j) \cdot \{x_0\}\bigr)$ produced by evaluating `subsetMonomial I` at
`dyadicGen R x₀`. -/
def dyadicSubsetMonomial (x₀ : X) {n : ℕ}
    (I : {S : Finset (Fin n) // S.Nonempty}) : ComTriMonomial X where
  head := Multiset.replicate (∑ r ∈ I.val, 2 ^ r.val) x₀
  tail := Multiset.replicate (∑ r ∈ Finset.univ \ I.val, 2 ^ r.val) x₀
  head_ne_zero := replicate_ne_zero (sum_two_pow_pos_of_nonempty I.property) x₀

@[simp, grind =] theorem dyadicSubsetMonomial_head (x₀ : X) {n : ℕ}
    (I : {S : Finset (Fin n) // S.Nonempty}) :
    (dyadicSubsetMonomial x₀ I).head = Multiset.replicate (∑ r ∈ I.val, 2 ^ r.val) x₀ := by rfl

@[simp, grind =] theorem dyadicSubsetMonomial_tail (x₀ : X) {n : ℕ}
    (I : {S : Finset (Fin n) // S.Nonempty}) :
    (dyadicSubsetMonomial x₀ I).tail =
      Multiset.replicate (∑ r ∈ Finset.univ \ I.val, 2 ^ r.val) x₀ := by rfl

private lemma multiset_sum_map_replicate {α β : Type*} (k : α → ℕ) (x₀ : β) (s : Multiset α) :
    (s.map fun r ↦ Multiset.replicate (k r) x₀).sum = Multiset.replicate (s.map k).sum x₀ := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons r t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.replicate_add]

variable (R) in
/-- Evaluating `subsetMonomial I` on `FreeComTriAlgebra R X` at `dyadicGen R x₀` yields the single
basis element `single (dyadicSubsetMonomial x₀ I) 1`. -/
@[simp, grind =]
theorem subsetMonomial_dyadicGen (x₀ : X) {n : ℕ}
    (I : {S : Finset (Fin n) // S.Nonempty}) :
    (comTriAlgebra R X).subsetMonomial I (dyadicGen R x₀) =
      single (dyadicSubsetMonomial x₀ I) 1 :=
  (subsetMonomial_pure_head (R := R) (fun r : Fin n ↦ Multiset.replicate (2 ^ r.val) x₀)
    (fun r ↦ replicate_ne_zero (Nat.two_pow_pos r.val) x₀) I).trans <|
    congrArg (single · 1) (ComTriMonomial.ext
      (by simp only [dyadicSubsetMonomial_head, multiset_sum_map_replicate, Finset.sum])
      (by simp only [dyadicSubsetMonomial_tail, multiset_sum_map_replicate, Finset.sum]))

private def pullCastSucc {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ i.castSucc ∈ S

private lemma sum_two_pow_split {m : ℕ} (S : Finset (Fin (m + 1))) :
    (∑ r ∈ S, 2 ^ r.val) =
      (∑ i ∈ pullCastSucc S, 2 ^ i.val) + if Fin.last m ∈ S then 2 ^ m else 0 := by
  have hsub : S = (pullCastSucc S).map Fin.castSuccEmb ∪
      if Fin.last m ∈ S then {Fin.last m} else ∅ := by
    ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;>
      (by_cases hl : Fin.last m ∈ S <;> simp [pullCastSucc, hl])
  have hdisj : Disjoint ((pullCastSucc S).map Fin.castSuccEmb)
      (if Fin.last m ∈ S then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
    by_cases hl : Fin.last m ∈ S <;> simp [hl]
  conv_lhs => rw [hsub]
  rw [Finset.sum_union hdisj, Finset.sum_map]; simp only [Fin.coe_castSuccEmb, Fin.val_castSucc]
  congr 1; by_cases hl : Fin.last m ∈ S <;> simp [hl]

private lemma sum_two_pow_univ_lt {n : ℕ} : (∑ r : Fin n, 2 ^ r.val) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h := sum_two_pow_split (Finset.univ : Finset (Fin (m + 1)))
    have hp : pullCastSucc (Finset.univ : Finset (Fin (m + 1))) = Finset.univ := by
      ext i; simp [pullCastSucc]
    rw [hp] at h; simp only [Finset.mem_univ, ↓reduceIte] at h
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
    omega

private lemma sum_two_pow_finset_inj {n : ℕ} :
    ∀ {S₁ S₂ : Finset (Fin n)},
      (∑ r ∈ S₁, 2 ^ r.val) = (∑ r ∈ S₂, 2 ^ r.val) → S₁ = S₂ := by
  induction n with
  | zero => intro S₁ S₂ _; exact Subsingleton.elim S₁ S₂
  | succ m ih =>
    intro S₁ S₂ hsum
    have hbound : ∀ T : Finset (Fin m), (∑ i ∈ T, 2 ^ i.val) < 2 ^ m := fun T ↦ by
      have huniv := (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
      have hle : (∑ i ∈ T, 2 ^ i.val) ≤ ∑ i : Fin m, 2 ^ i.val := by
        conv_rhs => rw [huniv, Finset.sum_union disjoint_sdiff_self_right]
        omega
      exact lt_of_le_of_lt hle sum_two_pow_univ_lt
    have h1 := hbound (pullCastSucc S₁); have h2 := hbound (pullCastSucc S₂)
    rw [sum_two_pow_split S₁, sum_two_pow_split S₂] at hsum
    have hlast : (Fin.last m ∈ S₁) ↔ (Fin.last m ∈ S₂) := by
      by_cases hl₁ : Fin.last m ∈ S₁ <;> by_cases hl₂ : Fin.last m ∈ S₂ <;>
        simp only [hl₁, hl₂, ↓reduceIte] at hsum ⊢ <;> omega
    have hpull : (∑ i ∈ pullCastSucc S₁, 2 ^ i.val) = (∑ i ∈ pullCastSucc S₂, 2 ^ i.val) := by
      by_cases hl₁ : Fin.last m ∈ S₁ <;> by_cases hl₂ : Fin.last m ∈ S₂ <;>
        simp only [hl₁, hl₂, ↓reduceIte] at hsum hlast <;> omega
    have hp := ih hpull
    ext x; refine Fin.lastCases hlast (fun i ↦ ?_) x
    simpa only [pullCastSucc, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp hp i

/-- For every single element `x₀ : X` (even when `X` is a singleton), `dyadicSubsetMonomial x₀` is
injective on nonempty subsets of `Fin n`. -/
theorem dyadicSubsetMonomial_injective (x₀ : X) {n : ℕ} :
    Function.Injective (dyadicSubsetMonomial x₀ (n := n)) := fun _ _ h ↦ by
  have hc := congrArg (fun m : ComTriMonomial X ↦ Multiset.card m.head) h
  simp only [dyadicSubsetMonomial_head, Multiset.card_replicate] at hc
  exact Subtype.ext (sum_two_pow_finset_inj hc)

/-- Over any nontrivial commutative semiring $R$, the Perm product of distinct generators in
`FreeComTriAlgebra R X` is non-commutative:
$\iota_R(x) \ast \iota_R(y) \neq \iota_R(y) \ast \iota_R(x)$. -/
theorem star_ι_ne_swap [Nontrivial R] {x y : X} (hxy : x ≠ y) :
    (comTriAlgebra R X).star (ι R x) (ι R y) ≠ (comTriAlgebra R X).star (ι R y) (ι R x) := by
  intro h
  have hm : (ComTriMonomial.ofGen x).star (ComTriMonomial.ofGen y) ≠
      (ComTriMonomial.ofGen y).star (ComTriMonomial.ofGen x) := fun hm ↦ by
    have hh := congrArg ComTriMonomial.head hm
    simp only [ComTriMonomial.star_head, ComTriMonomial.ofGen_head, Multiset.singleton_inj] at hh
    exact hxy hh
  have hc := congrArg (coord ((ComTriMonomial.ofGen x).star (ComTriMonomial.ofGen y))) h
  simp only [ι_def, star_single_single, mul_one, coord_single_same, coord_single_of_ne hm] at hc
  exact one_ne_zero hc

/-- Over any nontrivial commutative semiring $R$, the Perm and commutative products of any two
generators in `FreeComTriAlgebra R X` are distinct:
$\iota_R(x) \ast \iota_R(y) \neq \iota_R(x) \bullet \iota_R(y)$. -/
theorem star_ι_ne_bullet_ι_of_nontrivial [Nontrivial R] (x y : X) :
    (comTriAlgebra R X).star (ι R x) (ι R y) ≠ (comTriAlgebra R X).bullet (ι R x) (ι R y) := by
  intro h
  have hm : (ComTriMonomial.ofGen x).star (ComTriMonomial.ofGen y) ≠
      (ComTriMonomial.ofGen x).bullet (ComTriMonomial.ofGen y) := fun hm ↦ by
    have hh := congrArg (fun m : ComTriMonomial X ↦ Multiset.card m.head) hm
    simp at hh
  have hc := congrArg (coord ((ComTriMonomial.ofGen x).star (ComTriMonomial.ofGen y))) h
  simp only [ι_def, star_single_single, bullet_single_single, mul_one, coord_single_same,
    coord_single_of_ne hm] at hc
  exact one_ne_zero hc

/-- In `FreeComTriAlgebra ℤ (Fin 2)`, the Perm product of distinct generators is non-commutative:
$\iota_{\mathbb{Z}}(0) \ast \iota_{\mathbb{Z}}(1) \neq
\iota_{\mathbb{Z}}(1) \ast \iota_{\mathbb{Z}}(0)$. -/
theorem star_ι_zero_one_ne_one_zero :
    (comTriAlgebra ℤ (Fin 2)).star (ι ℤ (0 : Fin 2)) (ι ℤ 1) ≠
      (comTriAlgebra ℤ (Fin 2)).star (ι ℤ 1) (ι ℤ 0) :=
  star_ι_ne_swap (R := ℤ) (by decide : (0 : Fin 2) ≠ 1)

/-- In `FreeComTriAlgebra ℤ (Fin 2)`, the Perm and commutative products on generators are distinct:
$\iota_{\mathbb{Z}}(0) \ast \iota_{\mathbb{Z}}(1) \neq
\iota_{\mathbb{Z}}(0) \bullet \iota_{\mathbb{Z}}(1)$. -/
theorem star_ι_ne_bullet_ι :
    (comTriAlgebra ℤ (Fin 2)).star (ι ℤ (0 : Fin 2)) (ι ℤ 1) ≠
      (comTriAlgebra ℤ (Fin 2)).bullet (ι ℤ 0) (ι ℤ 1) :=
  star_ι_ne_bullet_ι_of_nontrivial (R := ℤ) (0 : Fin 2) 1

end BasisSeparation

end FreeComTriAlgebra

end RotaBaxter
