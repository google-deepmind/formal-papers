module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.GroupWithZero.Equiv
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Tracts, Morphisms, Near-Idempotency, and Canonical Hyperfield Examples

This module develops tracts with a null ideal, their additive inverse and formal-sum calculus,
near-idempotent tracts, tract morphisms and isomorphisms, and the three foundational examples
arising from fields, the Krasner hyperfield $\mathbb{K}$, and the tropical hyperfield $\mathbb{T}$.
The ideal-nullset convention follows Pomeranz, Definition 5.2. It models the idylls of Baker and
Lorscheid (2021, §1.2.2), a subclass of the tracts of Baker and Bowler (2019, §1.1), whose
nullset closure axiom requires only invariance under multiplication by units.

## Main declarations

- `Hyperstructure.toFormalSum`, `Hyperstructure.mapFormalSum`: canonical multiplicative embedding
  $F \hookrightarrow \mathbb{N}[F^\times]$ and semiring pushforward along `F₁ →*₀ F₂`.
- `Hyperstructure.Tract`, `Hyperstructure.Tract.ofExistsUnique`: typeclass of tracts with a null
  ideal (idylls) and constructor from unique additive inverses modulo a null ideal.
- `Hyperstructure.existsUnique_add_mem_nullIdeal`, `Hyperstructure.add_mem_nullIdeal_iff`,
  `Hyperstructure.toFormalSum_notMem_nullIdeal_of_ne_zero`, `Hyperstructure.one_notMem_nullIdeal`,
  `Hyperstructure.neg_eq_neg_one_mul`, `Hyperstructure.mul_mem_nullIdeal_iff_of_ne_zero`: core
  algebraic calculus of tracts.
- `Hyperstructure.Tract.IsNearIdempotent`,
  `Hyperstructure.Tract.eq_of_add_mem_nullIdeal_of_one_eq_neg_one`,
  `Hyperstructure.Tract.toFormalSum_add_mem_nullIdeal_iff_eq`: near-idempotent tracts and the
  self-inverse cancellation rule when $1 = -1$.
- `Hyperstructure.TractHom`, `Hyperstructure.TractEquiv`,
  `Hyperstructure.TractHom.isNearIdempotent`: morphisms and isomorphisms of tracts.
- `Hyperstructure.fieldEval`, `Hyperstructure.Tract.ofField`, `Hyperstructure.FieldTract`,
  `Hyperstructure.FieldTract.not_isNearIdempotent`,
  `Hyperstructure.FieldTract.not_isNearIdempotent_rat`: field tracts.
- `Hyperstructure.KrasnerTract`, `Hyperstructure.isNearIdempotent_krasner`,
  `Hyperstructure.TractHom.toKrasner`, `Hyperstructure.TractHom.instUniqueToKrasner`: the Krasner
  tract $\mathbb{K}$ and its universal terminal property.
- `Hyperstructure.TropicalTract`, `Hyperstructure.TropicalTract.mem_nullIdeal_iff_max_ge_two`,
  `Hyperstructure.isNearIdempotent_tropical`: the tropical tract $\mathbb{T}$.
- `Hyperstructure.isEmpty_tractHom_krasner_fieldTract`,
  `Hyperstructure.isEmpty_tractHom_tropical_fieldTract`,
  `Hyperstructure.isEmpty_tractEquiv_tropical_krasner`: categorical separation theorems.

## References

* M. Baker and N. Bowler, *Matroids over partial hyperstructures*, Adv. Math. 343 (2019), 821--863.
* M. Baker and O. Lorscheid, *The moduli space of matroids*, Adv. Math. 390 (2021), 107883,
  doi:10.1016/j.aim.2021.107883, §1.2.2 (ideal-nullset tracts, called idylls).
* M. Baker and O. Lorscheid, *Foundations of Matroids, Part 1: Matroids without Large Uniform
  Minors*, Mem. Amer. Math. Soc. 305 (2025), no. 1536.
* Ari Pomeranz, *Caged Retractions of Polymatroids*, arXiv:2608.17130 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u v w

namespace Hyperstructure

/-! ### Section 1: Formal Sum Embedding and Pushforward on Group-with-Zero Algebras -/

section FormalSums

variable {F F₁ F₂ F₃ : Type*} [CommGroupWithZero F] [CommGroupWithZero F₁]
  [CommGroupWithZero F₂] [CommGroupWithZero F₃]

/-- Canonical multiplicative embedding of $F$ into $\mathbb{N}[F^\times]$, mapping $0 \mapsto 0$
and each nonzero $a \in F$ to $\mathrm{single}(a, 1)$. -/
noncomputable def toFormalSum (a : F) : MonoidAlgebra ℕ Fˣ := by
  classical exact if ha : a = 0 then 0 else MonoidAlgebra.single (Units.mk0 a ha) 1

lemma toFormalSum_def (a : F) :
    toFormalSum a =
      by classical exact if ha : a = 0 then 0 else MonoidAlgebra.single (Units.mk0 a ha) 1 := by
  rfl

@[simp, grind =]
theorem toFormalSum_zero : toFormalSum (0 : F) = 0 := by simp [toFormalSum_def]

/-- Evaluation of `Hyperstructure.toFormalSum` at a nonzero element. -/
theorem toFormalSum_of_ne_zero {a : F} (ha : a ≠ 0) :
    toFormalSum a = MonoidAlgebra.single (Units.mk0 a ha) 1 := by simp [toFormalSum_def, ha]

@[simp, grind =]
theorem toFormalSum_coe_units (u : Fˣ) : toFormalSum (u : F) = MonoidAlgebra.single u 1 := by
  rw [toFormalSum_of_ne_zero u.ne_zero]; simp

@[simp, grind =]
theorem toFormalSum_one : toFormalSum (1 : F) = 1 := by
  simpa [MonoidAlgebra.one_def] using toFormalSum_coe_units (1 : Fˣ)

@[simp, grind =]
theorem toFormalSum_mul (a b : F) : toFormalSum (a * b) = toFormalSum a * toFormalSum b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [toFormalSum_of_ne_zero ha, toFormalSum_of_ne_zero hb,
    toFormalSum_of_ne_zero (mul_ne_zero ha hb), MonoidAlgebra.single_mul_single, Units.mk0_mul,
    one_mul]

@[simp, grind =]
theorem toFormalSum_pow (a : F) (n : ℕ) : toFormalSum (a ^ n) = toFormalSum a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, toFormalSum_mul, ih, pow_succ]

/-- The formal-sum embedding $F \hookrightarrow \mathbb{N}[F^\times]$ is injective. -/
theorem toFormalSum_injective : Function.Injective (toFormalSum (F := F)) := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · rw [toFormalSum_zero, toFormalSum_of_ne_zero hb] at h
      exact (Nat.one_ne_zero (by simpa using congrArg (fun x ↦ x.coeff (.mk0 b hb)) h.symm)).elim
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [toFormalSum_of_ne_zero ha, toFormalSum_zero] at h
      exact (Nat.one_ne_zero (by simpa using congrArg (fun x ↦ x.coeff (.mk0 a ha)) h)).elim
    · rw [toFormalSum_of_ne_zero ha, toFormalSum_of_ne_zero hb, ← MonoidAlgebra.coeff_inj] at h
      simpa [Finsupp.single_eq_single_iff] using h

@[simp, grind =]
theorem toFormalSum_eq_zero_iff {a : F} : toFormalSum a = 0 ↔ a = 0 :=
  ⟨fun h ↦ toFormalSum_injective (h.trans toFormalSum_zero.symm), fun h ↦ h ▸ toFormalSum_zero⟩

@[simp]
theorem toFormalSum_eq_iff {a b : F} : toFormalSum a = toFormalSum b ↔ a = b :=
  toFormalSum_injective.eq_iff

/-- Semiring homomorphism $\mathbb{N}[F_1^\times] \to \mathbb{N}[F_2^\times]$ induced by a
monoid-with-zero homomorphism $\varphi : F_1 \to F_2$. -/
noncomputable def mapFormalSum (φ : F₁ →*₀ F₂) :
    MonoidAlgebra ℕ F₁ˣ →+* MonoidAlgebra ℕ F₂ˣ :=
  MonoidAlgebra.mapDomainRingHom ℕ (Units.map φ.toMonoidHom)

lemma mapFormalSum_def (φ : F₁ →*₀ F₂) :
    mapFormalSum φ = MonoidAlgebra.mapDomainRingHom ℕ (Units.map φ.toMonoidHom) := by rfl

@[simp, grind =]
theorem mapFormalSum_single (φ : F₁ →*₀ F₂) (u : F₁ˣ) (n : ℕ) :
    mapFormalSum φ (MonoidAlgebra.single u n) =
      MonoidAlgebra.single (Units.map φ.toMonoidHom u) n := by simp [mapFormalSum_def]

@[simp, grind =]
theorem mapFormalSum_toFormalSum (φ : F₁ →*₀ F₂) (a : F₁) :
    mapFormalSum φ (toFormalSum a) = toFormalSum (φ a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [toFormalSum_of_ne_zero ha, mapFormalSum_single]
    simpa using (toFormalSum_coe_units (Units.map φ.toMonoidHom (Units.mk0 a ha))).symm

@[simp]
theorem mapFormalSum_id :
    mapFormalSum (MonoidWithZeroHom.id F) = RingHom.id (MonoidAlgebra ℕ Fˣ) := by
  have hid : Units.map (MonoidWithZeroHom.id F).toMonoidHom = MonoidHom.id Fˣ := by ext; rfl
  rw [mapFormalSum_def, hid, MonoidAlgebra.mapDomainRingHom_id]

/-- Functoriality of `Hyperstructure.mapFormalSum` under composition. -/
theorem mapFormalSum_comp (ψ : F₂ →*₀ F₃) (φ : F₁ →*₀ F₂) :
    mapFormalSum (ψ.comp φ) = (mapFormalSum ψ).comp (mapFormalSum φ) := by
  have hcomp :
      Units.map (ψ.comp φ).toMonoidHom =
        (Units.map ψ.toMonoidHom).comp (Units.map φ.toMonoidHom) := by ext; rfl
  rw [mapFormalSum_def, mapFormalSum_def, mapFormalSum_def, hcomp,
    MonoidAlgebra.mapDomainRingHom_comp]

@[simp]
theorem mapFormalSum_comp_apply (ψ : F₂ →*₀ F₃) (φ : F₁ →*₀ F₂) (x : MonoidAlgebra ℕ F₁ˣ) :
    mapFormalSum (ψ.comp φ) x = mapFormalSum ψ (mapFormalSum φ x) := by
  rw [mapFormalSum_comp, RingHom.comp_apply]

end FormalSums

/-! ### Section 2: Tracts with a Null Ideal and Additive Inverse Calculus -/

/-- A tract with a null ideal (an idyll) is a commutative group with zero $F$ equipped with
negation and an ideal $N_F \trianglelefteq \mathbb{N}[F^\times]$ such that $-a$ is the unique
$b \in F$ with $a + b \in N_F$. This is Pomeranz's tract convention (Definition 5.2) and the
idyll convention of Baker and Lorscheid (2021, §1.2.2), not the general Baker–Bowler tract:
requiring an ideal also imposes additive closure on the nullset. Extending `Neg F` avoids any
negation diamond on fields. -/
class Tract (F : Type u) extends CommGroupWithZero F, Neg F where
  /-- The null ideal $N_F \trianglelefteq \mathbb{N}[F^\times]$ of formal zero sums. -/
  nullIdeal : Ideal (MonoidAlgebra ℕ Fˣ)
  /-- Every element $a \in F$ cancels with its negation modulo the null ideal. -/
  add_neg_mem_nullIdeal : ∀ a : F, toFormalSum a + toFormalSum (-a) ∈ nullIdeal
  /-- Uniqueness of the additive inverse modulo the null ideal. -/
  eq_neg_of_add_mem_nullIdeal :
    ∀ {a b : F}, toFormalSum a + toFormalSum b ∈ nullIdeal → b = -a

/-- Construct a `Tract` structure from an ideal $I \trianglelefteq \mathbb{N}[F^\times]$ satisfying
$\forall a \in F,\; \exists! b \in F,\; a + b \in I$. -/
@[expose, instance_reducible]
noncomputable def Tract.ofExistsUnique {F : Type u} [CommGroupWithZero F]
    (I : Ideal (MonoidAlgebra ℕ Fˣ))
    (h : ∀ a : F, ∃! b : F, toFormalSum a + toFormalSum b ∈ I) : Tract F := by
  classical
  exact
    { neg := fun a ↦ (h a).choose
      nullIdeal := I
      add_neg_mem_nullIdeal := fun a ↦ (h a).choose_spec.1
      eq_neg_of_add_mem_nullIdeal := fun hab ↦ (h _).choose_spec.2 _ hab }

@[simp]
theorem Tract.nullIdeal_ofExistsUnique {F : Type u} [CommGroupWithZero F]
    (I : Ideal (MonoidAlgebra ℕ Fˣ))
    (h : ∀ a : F, ∃! b : F, toFormalSum a + toFormalSum b ∈ I) :
    (Tract.ofExistsUnique I h).nullIdeal = I := rfl

section TractCalculus

variable {F : Type u} [Tract F]

@[simp, grind =]
theorem add_mem_nullIdeal_iff {a b : F} :
    toFormalSum a + toFormalSum b ∈ Tract.nullIdeal ↔ b = -a :=
  ⟨Tract.eq_neg_of_add_mem_nullIdeal, fun h ↦ h ▸ Tract.add_neg_mem_nullIdeal a⟩

/-- Every element $a$ of a tract admits a unique $b$ with $a + b \in N_F$. -/
theorem existsUnique_add_mem_nullIdeal (a : F) :
    ∃! b : F, toFormalSum a + toFormalSum b ∈ Tract.nullIdeal :=
  ⟨-a, Tract.add_neg_mem_nullIdeal a, fun _ hb ↦ Tract.eq_neg_of_add_mem_nullIdeal hb⟩

@[simp, grind =]
theorem neg_zero_tract : -(0 : F) = 0 :=
  (Tract.eq_neg_of_add_mem_nullIdeal (a := (0 : F)) (b := 0) (by simp)).symm

/-- No nonzero single element of a tract lies in the null ideal. -/
theorem toFormalSum_notMem_nullIdeal_of_ne_zero {a : F} (ha : a ≠ 0) :
    toFormalSum a ∉ Tract.nullIdeal := by
  intro h
  have ha0 : a = -(0 : F) := Tract.eq_neg_of_add_mem_nullIdeal (by simpa using h)
  exact ha (ha0.trans neg_zero_tract)

/-- No unit basis element $\mathrm{single}(u, 1)$ lies in $N_F$. -/
theorem single_one_notMem_nullIdeal (u : Fˣ) :
    MonoidAlgebra.single u 1 ∉ Tract.nullIdeal (F := F) := by
  rw [← toFormalSum_coe_units]; exact toFormalSum_notMem_nullIdeal_of_ne_zero u.ne_zero

/-- The multiplicative identity $1 \in \mathbb{N}[F^\times]$ never lies in $N_F$. -/
theorem one_notMem_nullIdeal : (1 : MonoidAlgebra ℕ Fˣ) ∉ Tract.nullIdeal (F := F) := by
  rw [← toFormalSum_one]; exact toFormalSum_notMem_nullIdeal_of_ne_zero one_ne_zero

/-- The null ideal of a tract is always proper. -/
theorem nullIdeal_ne_top : Tract.nullIdeal (F := F) ≠ ⊤ :=
  (Ideal.ne_top_iff_one _).mpr one_notMem_nullIdeal

/-- In any tract, negation is multiplication by $-1$. -/
theorem neg_eq_neg_one_mul (a : F) : -a = (-1 : F) * a := by
  symm
  apply Tract.eq_neg_of_add_mem_nullIdeal
  have ha := Ideal.mul_mem_right (toFormalSum a) Tract.nullIdeal (Tract.add_neg_mem_nullIdeal 1)
  simpa [add_mul, ← toFormalSum_mul] using ha

@[simp, grind =]
theorem neg_neg_tract (a : F) : -(-a) = a :=
  (Tract.eq_neg_of_add_mem_nullIdeal (by rw [add_comm]; exact Tract.add_neg_mem_nullIdeal a)).symm

/-- In any tract, $(-1) \cdot (-1) = 1$. -/
theorem neg_one_sq : (-1 : F) * (-1 : F) = 1 := by
  rw [← neg_eq_neg_one_mul (-1 : F), neg_neg_tract]

/-- The element $-1$ in a tract is nonzero. -/
theorem neg_one_ne_zero : (-1 : F) ≠ 0 := fun h ↦
  one_ne_zero (α := F) (by simpa [h] using (neg_one_sq (F := F)).symm)

@[simp]
theorem neg_eq_zero_iff {a : F} : -a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by simpa [h] using (neg_neg_tract a).symm, fun h ↦ by rw [h, neg_zero_tract]⟩

@[simp, grind =]
theorem neg_mul_tract (a b : F) : (-a) * b = -(a * b) := by
  rw [neg_eq_neg_one_mul a, mul_assoc, ← neg_eq_neg_one_mul (a * b)]

@[simp, grind =]
theorem mul_neg_tract (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm a (-b), neg_mul_tract, mul_comm b a]

/-- Multiplying a formal sum by a nonzero element preserves and reflects null-ideal membership. -/
theorem mul_mem_nullIdeal_iff_of_ne_zero {u : F} (hu : u ≠ 0) {x : MonoidAlgebra ℕ Fˣ} :
    toFormalSum u * x ∈ Tract.nullIdeal ↔ x ∈ Tract.nullIdeal :=
  ⟨fun h ↦ by
    simpa [← mul_assoc, ← toFormalSum_mul, inv_mul_cancel₀ hu] using
      Ideal.mul_mem_left Tract.nullIdeal (toFormalSum u⁻¹) h,
   Ideal.mul_mem_left Tract.nullIdeal (toFormalSum u)⟩

end TractCalculus

/-! ### Section 3: Near-Idempotent Tracts -/

namespace Tract

/-- A tract $F$ is *near-idempotent* if $1 = -1$ and $1 + 1 + x \in N_F$ for some
$x \in F^\times$, as in Pomeranz, Definition 7.1. -/
def IsNearIdempotent (F : Type u) [Tract F] : Prop :=
  (1 : F) = -1 ∧
    ∃ x : Fˣ, (1 : MonoidAlgebra ℕ Fˣ) + 1 + MonoidAlgebra.single x 1 ∈ Tract.nullIdeal

lemma isNearIdempotent_def (F : Type u) [Tract F] :
    IsNearIdempotent F =
      ((1 : F) = -1 ∧
        ∃ x : Fˣ, (1 : MonoidAlgebra ℕ Fˣ) + 1 + MonoidAlgebra.single x 1 ∈ Tract.nullIdeal) := by
  rfl

@[simp, grind =]
theorem isNearIdempotent_iff (F : Type u) [Tract F] :
    IsNearIdempotent F ↔
      (1 : F) = -1 ∧
        ∃ x : Fˣ, (1 : MonoidAlgebra ℕ Fˣ) + 1 + MonoidAlgebra.single x 1 ∈ Tract.nullIdeal :=
  Iff.rfl

/-- In a tract with $1 = -1$, every element equals its own additive inverse. -/
theorem neg_eq_self_of_one_eq_neg_one {F : Type u} [Tract F] (h1 : (1 : F) = -1) (a : F) :
    -a = a := by rw [neg_eq_neg_one_mul, ← h1, one_mul]

/-- When $1 = -1$, two elements sum into the null ideal only if they are equal. -/
theorem eq_of_add_mem_nullIdeal_of_one_eq_neg_one {F : Type u} [Tract F] (h1 : (1 : F) = -1)
    {a b : F} (h : toFormalSum a + toFormalSum b ∈ Tract.nullIdeal) : a = b := by
  rw [eq_neg_of_add_mem_nullIdeal h, neg_eq_self_of_one_eq_neg_one h1]

/-- Characterization of two-term null-ideal sums when $1 = -1$. -/
theorem toFormalSum_add_mem_nullIdeal_iff_eq {F : Type u} [Tract F] (h1 : (1 : F) = -1)
    {a b : F} : toFormalSum a + toFormalSum b ∈ Tract.nullIdeal ↔ a = b := by
  rw [add_mem_nullIdeal_iff, neg_eq_self_of_one_eq_neg_one h1, eq_comm]

/-- A near-idempotent tract satisfies $1 = -1$. -/
theorem IsNearIdempotent.one_eq_neg_one {F : Type u} [Tract F] (h : IsNearIdempotent F) :
    (1 : F) = -1 := h.1

/-- Every element of a near-idempotent tract is self-inverse under negation. -/
theorem IsNearIdempotent.neg_eq_self {F : Type u} [Tract F] (h : IsNearIdempotent F) (a : F) :
    -a = a := neg_eq_self_of_one_eq_neg_one h.1 a

end Tract

/-! ### Section 4: Morphisms and Isomorphisms of Tracts -/

/-- A morphism of tracts $\varphi : F_1 \to F_2$ is a monoid-with-zero homomorphism whose induced
semiring homomorphism sends $N_{F_1}$ into $N_{F_2}$. -/
structure TractHom (F₁ : Type u) (F₂ : Type v) [Tract F₁] [Tract F₂] extends F₁ →*₀ F₂ where
  /-- Null-ideal preservation under the induced formal-sum homomorphism. -/
  map_nullIdeal' :
    ∀ {x : MonoidAlgebra ℕ F₁ˣ},
      x ∈ Tract.nullIdeal (F := F₁) →
        Hyperstructure.mapFormalSum toMonoidWithZeroHom x ∈ Tract.nullIdeal (F := F₂)

namespace TractHom

section Basic

variable {F₁ : Type u} {F₂ : Type v} {F₃ : Type w} [Tract F₁] [Tract F₂] [Tract F₃]

/-- Function coercion for tract morphisms. -/
instance instFunLike : FunLike (TractHom F₁ F₂) F₁ F₂ where
  coe φ := φ.toMonoidWithZeroHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- Monoid-with-zero homomorphism class instance for `TractHom`. -/
instance instMonoidWithZeroHomClass : MonoidWithZeroHomClass (TractHom F₁ F₂) F₁ F₂ where
  map_mul φ := φ.map_mul'
  map_one φ := φ.map_one'
  map_zero φ := φ.map_zero'

@[simp] theorem coe_toMonoidWithZeroHom (φ : TractHom F₁ F₂) : ⇑φ.toMonoidWithZeroHom = ⇑φ := rfl

@[simp] theorem toMonoidWithZeroHom_apply (φ : TractHom F₁ F₂) (a : F₁) :
    φ.toMonoidWithZeroHom a = φ a := rfl

@[ext]
theorem ext {φ ψ : TractHom F₁ F₂} (h : ∀ a, φ a = ψ a) : φ = ψ := DFunLike.ext φ ψ h

/-- Induced semiring homomorphism $\mathbb{N}[F_1^\times] \to \mathbb{N}[F_2^\times]$. -/
noncomputable def mapFormalSum (φ : TractHom F₁ F₂) :
    MonoidAlgebra ℕ F₁ˣ →+* MonoidAlgebra ℕ F₂ˣ :=
  Hyperstructure.mapFormalSum φ.toMonoidWithZeroHom

lemma mapFormalSum_def (φ : TractHom F₁ F₂) :
    φ.mapFormalSum = Hyperstructure.mapFormalSum φ.toMonoidWithZeroHom := by rfl

@[simp, grind =]
theorem mapFormalSum_toFormalSum (φ : TractHom F₁ F₂) (a : F₁) :
    φ.mapFormalSum (toFormalSum a) = toFormalSum (φ a) :=
  Hyperstructure.mapFormalSum_toFormalSum φ.toMonoidWithZeroHom a

@[simp, grind =]
theorem mapFormalSum_single (φ : TractHom F₁ F₂) (u : F₁ˣ) (n : ℕ) :
    φ.mapFormalSum (MonoidAlgebra.single u n) =
      MonoidAlgebra.single (Units.map φ.toMonoidWithZeroHom.toMonoidHom u) n :=
  Hyperstructure.mapFormalSum_single φ.toMonoidWithZeroHom u n

/-- A tract morphism maps the source null ideal into the target null ideal. -/
theorem map_nullIdeal (φ : TractHom F₁ F₂) {x : MonoidAlgebra ℕ F₁ˣ}
    (hx : x ∈ Tract.nullIdeal (F := F₁)) : φ.mapFormalSum x ∈ Tract.nullIdeal (F := F₂) :=
  φ.map_nullIdeal' hx

/-- Preservation of zero by a tract morphism. -/
protected theorem map_zero (φ : TractHom F₁ F₂) : φ 0 = 0 := _root_.map_zero φ

/-- Preservation of one by a tract morphism. -/
protected theorem map_one (φ : TractHom F₁ F₂) : φ 1 = 1 := _root_.map_one φ

/-- Preservation of multiplication by a tract morphism. -/
protected theorem map_mul (φ : TractHom F₁ F₂) (a b : F₁) : φ (a * b) = φ a * φ b :=
  _root_.map_mul φ a b

@[simp, grind =]
theorem map_neg (φ : TractHom F₁ F₂) (a : F₁) : φ (-a) = -φ a := by
  apply Tract.eq_neg_of_add_mem_nullIdeal
  simpa [map_add] using φ.map_nullIdeal (Tract.add_neg_mem_nullIdeal a)

/-- A tract morphism sends an element to zero if and only if the element is zero. -/
theorem eq_zero_iff (φ : TractHom F₁ F₂) {a : F₁} : φ a = 0 ↔ a = 0 :=
  MonoidWithZeroHom.map_eq_zero_iff (f := φ.toMonoidWithZeroHom)

/-- A tract morphism preserves and reflects nonzeroness. -/
theorem ne_zero_iff (φ : TractHom F₁ F₂) {a : F₁} : φ a ≠ 0 ↔ a ≠ 0 := φ.eq_zero_iff.not

/-- Identity morphism of a tract. -/
protected def id (F : Type u) [Tract F] : TractHom F F where
  toMonoidWithZeroHom := MonoidWithZeroHom.id F
  map_nullIdeal' hx := by simpa using hx

@[simp] theorem id_apply (F : Type u) [Tract F] (a : F) : TractHom.id F a = a := by rfl

/-- Composition of tract morphisms. -/
def comp (ψ : TractHom F₂ F₃) (φ : TractHom F₁ F₂) : TractHom F₁ F₃ where
  toMonoidWithZeroHom := ψ.toMonoidWithZeroHom.comp φ.toMonoidWithZeroHom
  map_nullIdeal' hx := by
    rw [Hyperstructure.mapFormalSum_comp_apply]
    exact ψ.map_nullIdeal (φ.map_nullIdeal hx)

@[simp]
theorem comp_apply (ψ : TractHom F₂ F₃) (φ : TractHom F₁ F₂) (a : F₁) :
    (ψ.comp φ) a = ψ (φ a) := by rfl

@[simp] theorem comp_id (φ : TractHom F₁ F₂) : φ.comp (TractHom.id F₁) = φ := by ext; simp

@[simp] theorem id_comp (φ : TractHom F₁ F₂) : (TractHom.id F₂).comp φ = φ := by ext; simp

/-- Near-idempotency pushes forward along any tract morphism. -/
theorem isNearIdempotent (φ : TractHom F₁ F₂) (h : Tract.IsNearIdempotent F₁) :
    Tract.IsNearIdempotent F₂ := by
  rcases h with ⟨h1, u, hu⟩
  refine ⟨?_, Units.map φ.toMonoidWithZeroHom.toMonoidHom u, ?_⟩
  · calc
      (1 : F₂) = φ 1 := (TractHom.map_one φ).symm
      _ = φ (-1) := by rw [← h1]
      _ = -1 := by rw [map_neg, TractHom.map_one]
  · simpa [map_add, map_one] using φ.map_nullIdeal hu

end Basic

end TractHom

/-- An isomorphism of tracts $F_1 \simeq F_2$ is a multiplicative equivalence whose induced map on
formal sums preserves and reflects membership in the null ideals. -/
structure TractEquiv (F₁ : Type u) (F₂ : Type v) [Tract F₁] [Tract F₂] extends F₁ ≃* F₂ where
  /-- Two-way preservation of null-ideal membership under the induced map on formal sums. -/
  mem_nullIdeal_iff' :
    ∀ {x : MonoidAlgebra ℕ F₁ˣ},
      Hyperstructure.mapFormalSum (MulEquiv.toMonoidWithZeroHom toMulEquiv) x ∈
          Tract.nullIdeal (F := F₂) ↔
        x ∈ Tract.nullIdeal (F := F₁)

namespace TractEquiv

section Basic

variable {F₁ : Type u} {F₂ : Type v} {F₃ : Type w} [Tract F₁] [Tract F₂] [Tract F₃]

/-- Equivalence-like coercion for tract isomorphisms. -/
instance instEquivLike : EquivLike (TractEquiv F₁ F₂) F₁ F₂ where
  coe e := e.toMulEquiv
  inv e := e.toMulEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- Multiplicative-equivalence class instance for `TractEquiv`. -/
instance instMulEquivClass : MulEquivClass (TractEquiv F₁ F₂) F₁ F₂ where
  map_mul e := e.map_mul'

@[ext]
theorem ext {e₁ e₂ : TractEquiv F₁ F₂} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying forward tract morphism of a tract isomorphism. -/
def toTractHom (e : TractEquiv F₁ F₂) : TractHom F₁ F₂ where
  toMonoidWithZeroHom := e.toMulEquiv.toMonoidWithZeroHom
  map_nullIdeal' hx := e.mem_nullIdeal_iff'.mpr hx

@[simp] theorem toTractHom_apply (e : TractEquiv F₁ F₂) (a : F₁) : e.toTractHom a = e a := by rfl

@[simp]
theorem mem_nullIdeal_iff (e : TractEquiv F₁ F₂) {x : MonoidAlgebra ℕ F₁ˣ} :
    e.toTractHom.mapFormalSum x ∈ Tract.nullIdeal (F := F₂) ↔ x ∈ Tract.nullIdeal (F := F₁) :=
  e.mem_nullIdeal_iff'

@[simp] theorem map_neg (e : TractEquiv F₁ F₂) (a : F₁) : e (-a) = -e a := e.toTractHom.map_neg a

/-- Reflexive tract isomorphism. -/
protected def refl (F : Type u) [Tract F] : TractEquiv F F where
  toMulEquiv := MulEquiv.refl F
  mem_nullIdeal_iff' := by
    have hid : (MulEquiv.refl F).toMonoidWithZeroHom = MonoidWithZeroHom.id F := by ext; rfl
    simp [hid]

@[simp] theorem refl_apply (F : Type u) [Tract F] (a : F) : TractEquiv.refl F a = a := by rfl

/-- Inverse of a tract isomorphism. -/
def symm (e : TractEquiv F₁ F₂) : TractEquiv F₂ F₁ where
  toMulEquiv := e.toMulEquiv.symm
  mem_nullIdeal_iff' {y} := by
    have hcomp :
        e.toMulEquiv.toMonoidWithZeroHom.comp e.toMulEquiv.symm.toMonoidWithZeroHom =
          MonoidWithZeroHom.id F₂ := by ext a; exact e.apply_symm_apply a
    rw [← e.mem_nullIdeal_iff', ← Hyperstructure.mapFormalSum_comp_apply, hcomp,
      Hyperstructure.mapFormalSum_id, RingHom.id_apply]

@[simp] theorem symm_apply_apply (e : TractEquiv F₁ F₂) (a : F₁) : e.symm (e a) = a :=
  e.toMulEquiv.symm_apply_apply a

@[simp] theorem apply_symm_apply (e : TractEquiv F₁ F₂) (b : F₂) : e (e.symm b) = b :=
  e.toMulEquiv.apply_symm_apply b

/-- Transitive composition of tract isomorphisms. -/
def trans (e₁ : TractEquiv F₁ F₂) (e₂ : TractEquiv F₂ F₃) : TractEquiv F₁ F₃ where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  mem_nullIdeal_iff' {x} := by
    have hcomp :
        (e₁.toMulEquiv.trans e₂.toMulEquiv).toMonoidWithZeroHom =
          e₂.toMulEquiv.toMonoidWithZeroHom.comp e₁.toMulEquiv.toMonoidWithZeroHom := by ext; rfl
    rw [hcomp, Hyperstructure.mapFormalSum_comp_apply, e₂.mem_nullIdeal_iff',
      e₁.mem_nullIdeal_iff']

@[simp]
theorem trans_apply (e₁ : TractEquiv F₁ F₂) (e₂ : TractEquiv F₂ F₃) (a : F₁) :
    (e₁.trans e₂) a = e₂ (e₁ a) := by rfl

/-- Near-idempotency is invariant under tract isomorphism. -/
theorem isNearIdempotent_iff (e : TractEquiv F₁ F₂) :
    Tract.IsNearIdempotent F₁ ↔ Tract.IsNearIdempotent F₂ :=
  ⟨e.toTractHom.isNearIdempotent, e.symm.toTractHom.isNearIdempotent⟩

end Basic

end TractEquiv

/-! ### Section 5: Canonical Examples: Fields, Krasner Tract, and Tropical Tract -/

/-- Canonical evaluation homomorphism $\mathbb{N}[K^\times] \to K$ into a field $K$. -/
noncomputable def fieldEval (K : Type u) [Field K] : MonoidAlgebra ℕ Kˣ →+* K :=
  MonoidAlgebra.liftNCRingHom (Nat.castRingHom K) (Units.coeHom K) fun n _ ↦ Nat.cast_commute n _

lemma fieldEval_def (K : Type u) [Field K] :
    fieldEval K =
      MonoidAlgebra.liftNCRingHom (Nat.castRingHom K) (Units.coeHom K)
        fun n _ ↦ Nat.cast_commute n _ := by rfl

@[simp, grind =]
theorem fieldEval_single {K : Type u} [Field K] (u : Kˣ) (n : ℕ) :
    fieldEval K (MonoidAlgebra.single u n) = (n : K) * (u : K) := by simp [fieldEval_def]

@[simp, grind =]
theorem fieldEval_toFormalSum {K : Type u} [Field K] (a : K) :
    fieldEval K (toFormalSum a) = a := by
  rcases eq_or_ne a 0 with rfl | ha <;> simp [toFormalSum_of_ne_zero, *]

/-- Canonical tract structure on any field $K$, with null ideal $\ker(\mathrm{fieldEval}_K)$ and
field negation. -/
@[expose, instance_reducible]
noncomputable def Tract.ofField (K : Type u) [Field K] : Tract K where
  nullIdeal := RingHom.ker (fieldEval K)
  add_neg_mem_nullIdeal a := by simp [RingHom.mem_ker]
  eq_neg_of_add_mem_nullIdeal h := eq_neg_of_add_eq_zero_right (by simpa [RingHom.mem_ker] using h)

/-- Wrapper type equipping any field $K$ with its canonical `Tract` instance. -/
@[ext]
structure FieldTract (K : Type u) where
  /-- Underlying field element. -/
  val : K

namespace FieldTract

/-- Equivalence between `FieldTract K` and `K`. -/
def equiv (K : Type u) : FieldTract K ≃ K where
  toFun := val
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp] theorem equiv_apply {K : Type u} (x : FieldTract K) : equiv K x = x.val := by rfl

@[simp] theorem equiv_symm_apply {K : Type u} (a : K) : (equiv K).symm a = ⟨a⟩ := by rfl

section Field

variable {K : Type u} [Field K]

/-- Zero element of `FieldTract K`. -/
instance instZero : Zero (FieldTract K) := ⟨⟨0⟩⟩

/-- Multiplicative identity of `FieldTract K`. -/
instance instOne : One (FieldTract K) := ⟨⟨1⟩⟩

/-- Negation on `FieldTract K`. -/
instance instNeg : Neg (FieldTract K) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Multiplication on `FieldTract K`. -/
instance instMul : Mul (FieldTract K) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Multiplicative inversion on `FieldTract K`. -/
instance instInv : Inv (FieldTract K) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `FieldTract K`. -/
instance instDiv : Div (FieldTract K) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

@[simp] theorem val_zero : (0 : FieldTract K).val = 0 := rfl

@[simp] theorem val_one : (1 : FieldTract K).val = 1 := rfl

@[simp] theorem val_neg (x : FieldTract K) : (-x).val = -x.val := rfl

@[simp] theorem val_mul (x y : FieldTract K) : (x * y).val = x.val * y.val := rfl

@[simp] theorem val_inv (x : FieldTract K) : x⁻¹.val = x.val⁻¹ := rfl

@[simp] theorem val_div (x y : FieldTract K) : (x / y).val = x.val / y.val := rfl

/-- Commutative group-with-zero structure on `FieldTract K`. -/
instance instCommGroupWithZero : CommGroupWithZero (FieldTract K) where
  mul_assoc a b c := by ext; exact mul_assoc a.val b.val c.val
  one_mul a := by ext; exact one_mul a.val
  mul_one a := by ext; exact mul_one a.val
  mul_comm a b := by ext; exact mul_comm a.val b.val
  zero_mul a := by ext; exact zero_mul a.val
  mul_zero a := by ext; exact mul_zero a.val
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩
  inv_zero := by ext; exact inv_zero
  mul_inv_cancel a ha := by ext; exact mul_inv_cancel₀ fun h ↦ ha (FieldTract.ext h)
  div_eq_mul_inv a b := by ext; exact div_eq_mul_inv a.val b.val

variable (K) in
/-- Multiplicative equivalence from `FieldTract K` to `K`. -/
def mulEquiv : FieldTract K ≃* K where
  toEquiv := equiv K
  map_mul' _ _ := rfl

@[simp] theorem mulEquiv_apply (x : FieldTract K) : mulEquiv K x = x.val := by rfl

variable (K) in
/-- Evaluation homomorphism $\mathbb{N}[(\mathrm{FieldTract}\,K)^\times] \to K$. -/
noncomputable def evalHom : MonoidAlgebra ℕ (FieldTract K)ˣ →+* K :=
  (fieldEval K).comp (mapFormalSum (mulEquiv K).toMonoidWithZeroHom)

@[simp]
theorem evalHom_toFormalSum (x : FieldTract K) : evalHom K (toFormalSum x) = x.val := by
  simp [evalHom]

@[simp]
theorem evalHom_single (u : (FieldTract K)ˣ) (n : ℕ) :
    evalHom K (MonoidAlgebra.single u n) = (n : K) * (u : FieldTract K).val := by
  simp [evalHom]

variable (K) in
/-- Canonical tract instance on `FieldTract K`. -/
noncomputable instance instTract : Tract (FieldTract K) where
  nullIdeal := RingHom.ker (evalHom K)
  add_neg_mem_nullIdeal x := by simp [RingHom.mem_ker]
  eq_neg_of_add_mem_nullIdeal h :=
    FieldTract.ext (eq_neg_of_add_eq_zero_right (by simpa [RingHom.mem_ker] using h))

@[simp]
theorem mem_nullIdeal_iff {x : MonoidAlgebra ℕ (FieldTract K)ˣ} :
    x ∈ Tract.nullIdeal ↔ evalHom K x = 0 := Iff.rfl

variable (K) in
/-- No field tract is near-idempotent, regardless of characteristic. -/
theorem not_isNearIdempotent : ¬ Tract.IsNearIdempotent (FieldTract K) := by
  rintro ⟨h1, u, hu⟩
  have h1val : (1 : K) + 1 = 0 := by
    have hneg : (1 : K) = -1 := congrArg val h1
    exact (congrArg (1 + ·) hneg).trans (add_neg_cancel 1)
  have huval : (1 : K) + 1 + (u : FieldTract K).val = 0 := by
    simpa [mem_nullIdeal_iff, map_add, map_one] using hu
  rw [h1val, zero_add] at huval
  exact u.ne_zero (FieldTract.ext huval)

end Field

/-- In particular, the rational field tract `FieldTract ℚ` is not near-idempotent. -/
theorem not_isNearIdempotent_rat : ¬ Tract.IsNearIdempotent (FieldTract ℚ) :=
  not_isNearIdempotent ℚ

end FieldTract

private noncomputable def formalSumCard {G : Type*} [Monoid G] : MonoidAlgebra ℕ G →+* ℕ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℕ) 1 fun _ _ ↦ Commute.all _ _

private lemma formalSumCard_single {G : Type*} [Monoid G] (g : G) (n : ℕ) :
    formalSumCard (MonoidAlgebra.single g n) = n := by simp [formalSumCard]

private lemma formalSumCard_eq_sum {G : Type*} [Monoid G] (x : MonoidAlgebra ℕ G) :
    formalSumCard x = x.coeff.sum fun _ n ↦ n := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  | single g n => simp [formalSumCard_single]

private lemma formalSumCard_eq_zero_iff {G : Type*} [Monoid G] {x : MonoidAlgebra ℕ G} :
    formalSumCard x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  rw [formalSumCard_eq_sum, Finsupp.sum] at h
  ext g
  simp only [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  by_contra hg
  have hle := Finset.single_le_sum (f := x.coeff) (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hg)
  omega

private lemma exists_single_of_formalSumCard_eq_one {G : Type*} [Monoid G]
    {x : MonoidAlgebra ℕ G} (h : formalSumCard x = 1) :
    ∃ g : G, x = MonoidAlgebra.single g 1 := by
  classical
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  obtain ⟨g, hg⟩ : x.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hc ↦ hx0 (MonoidAlgebra.coeff_injective hc)
  have hsum : ∑ a ∈ x.coeff.support, x.coeff a = 1 := by
    simpa [formalSumCard_eq_sum, Finsupp.sum] using h
  have hgpos : 1 ≤ x.coeff g := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hg)
  have hsplit := Finset.add_sum_erase x.coeff.support x.coeff hg
  refine ⟨g, ?_⟩
  ext a
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hga
  · subst hga; omega
  · by_contra hane
    have hle := Finset.single_le_sum (f := x.coeff) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hga, Finsupp.mem_support_iff.mpr hane⟩)
    omega

private lemma formalSumCard_mapFormalSum {F₁ F₂ : Type*} [CommGroupWithZero F₁]
    [CommGroupWithZero F₂] (φ : F₁ →*₀ F₂) (x : MonoidAlgebra ℕ F₁ˣ) :
    formalSumCard (mapFormalSum φ x) = formalSumCard x := by
  induction x using MonoidAlgebra.induction_linear <;> simp [map_add, formalSumCard_single, *]

/-- Carrier of the Krasner hyperfield $\mathbb{K} = \{0, 1\}$. -/
inductive KrasnerTract : Type
  | /-- Absorbing zero element of $\mathbb{K}$. -/ zero : KrasnerTract
  | /-- Multiplicative identity element of $\mathbb{K}$. -/ one : KrasnerTract
  deriving DecidableEq

namespace KrasnerTract

/-- Zero element of `KrasnerTract`. -/
instance instZero : Zero KrasnerTract := ⟨zero⟩

/-- Multiplicative identity of `KrasnerTract`. -/
instance instOne : One KrasnerTract := ⟨one⟩

/-- Self-inverse negation $-x = x$ on `KrasnerTract`. -/
instance instNeg : Neg KrasnerTract := ⟨id⟩

/-- Multiplicative inversion on `KrasnerTract`. -/
instance instInv : Inv KrasnerTract := ⟨id⟩

/-- Multiplication on `KrasnerTract`. -/
instance instMul : Mul KrasnerTract where
  mul | one, one => one | _, _ => zero

/-- Division on `KrasnerTract`. -/
instance instDiv : Div KrasnerTract := ⟨(· * ·)⟩

/-- Constructor `zero` equals `0` in `KrasnerTract`. -/
theorem zero_eq : zero = (0 : KrasnerTract) := rfl

/-- Constructor `one` equals `1` in `KrasnerTract`. -/
theorem one_eq : one = (1 : KrasnerTract) := rfl

@[simp] theorem neg_eq_self (x : KrasnerTract) : -x = x := rfl

/-- Exhaustive dichotomy for `KrasnerTract`. -/
theorem eq_zero_or_eq_one (x : KrasnerTract) : x = 0 ∨ x = 1 := by
  cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Finite two-element enumeration of `KrasnerTract`. -/
instance instFintype : Fintype KrasnerTract where
  elems := {0, 1}
  complete x := by rcases eq_zero_or_eq_one x with rfl | rfl <;> simp

/-- Commutative group-with-zero structure on `KrasnerTract`. -/
instance instCommGroupWithZero : CommGroupWithZero KrasnerTract where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by cases a with | zero => exact (ha rfl).elim | one => rfl
  div_eq_mul_inv _ _ := rfl

/-- The unit group $\mathbb{K}^\times$ is a singleton generated by $1$. -/
instance instUniqueUnits : Unique KrasnerTractˣ where
  default := 1
  uniq u := by
    ext
    exact (eq_zero_or_eq_one (u : KrasnerTract)).resolve_left u.ne_zero

/-- Null ideal $N_{\mathbb{K}} \trianglelefteq \mathbb{N}[\mathbb{K}^\times]$ of empty sums and
formal sums of total multiplicity at least $2$. -/
noncomputable def nullIdeal : Ideal (MonoidAlgebra ℕ KrasnerTractˣ) where
  carrier := {x | x = 0 ∨ 2 ≤ x.coeff.sum fun _ n ↦ n}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, ← formalSumCard_eq_sum] at hx hy ⊢
    rcases hx with rfl | hx; · simpa using hy
    right; rw [map_add]; omega
  zero_mem' := Or.inl rfl
  smul_mem' c {x} hx := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, ← formalSumCard_eq_sum] at hx ⊢
    rcases eq_or_ne c 0 with rfl | hc; · left; simp
    rcases hx with rfl | hx; · left; simp
    right
    rw [map_mul]
    exact le_trans (by omega : 2 ≤ 1 * 2)
      (Nat.mul_le_mul (Nat.pos_of_ne_zero (formalSumCard_eq_zero_iff.not.mpr hc)) hx)

@[simp]
theorem mem_nullIdeal_iff {x : MonoidAlgebra ℕ KrasnerTractˣ} :
    x ∈ nullIdeal ↔ x = 0 ∨ 2 ≤ x.coeff.sum fun _ n ↦ n := Iff.rfl

end KrasnerTract

/-- Tract structure with a null ideal on the Krasner hyperfield $\mathbb{K}$. -/
noncomputable instance instTractKrasner : Tract KrasnerTract where
  nullIdeal := KrasnerTract.nullIdeal
  add_neg_mem_nullIdeal a := by
    rcases KrasnerTract.eq_zero_or_eq_one a with rfl | rfl
    · left; simp
    · right
      rw [← formalSumCard_eq_sum]
      simp [KrasnerTract.neg_eq_self, map_add, map_one]
  eq_neg_of_add_mem_nullIdeal {a b} h := by
    rw [KrasnerTract.mem_nullIdeal_iff, ← formalSumCard_eq_sum] at h
    rw [KrasnerTract.neg_eq_self]
    rcases KrasnerTract.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases KrasnerTract.eq_zero_or_eq_one b with rfl | rfl
    · rfl
    · exfalso
      rcases h with h0 | h2
      · have h1 : formalSumCard (toFormalSum (0 : KrasnerTract) + toFormalSum 1) = 1 := by simp
        rw [h0, map_zero] at h1; exact Nat.zero_ne_one h1
      · simp at h2
    · exfalso
      rcases h with h0 | h2
      · have h1 : formalSumCard (toFormalSum (1 : KrasnerTract) + toFormalSum 0) = 1 := by simp
        rw [h0, map_zero] at h1; exact Nat.zero_ne_one h1
      · simp at h2
    · rfl

/-- The Krasner tract $\mathbb{K}$ is near-idempotent ($1 + 1 + 1 \in N_{\mathbb{K}}$). -/
theorem isNearIdempotent_krasner : Tract.IsNearIdempotent KrasnerTract := by
  refine ⟨rfl, 1, ?_⟩
  change _ ∈ KrasnerTract.nullIdeal
  rw [KrasnerTract.mem_nullIdeal_iff, ← formalSumCard_eq_sum]
  right
  simp [map_add, formalSumCard_single]

private noncomputable def toKrasnerFun {F : Type u} [Zero F] (a : F) : KrasnerTract := by
  classical exact if a = 0 then 0 else 1

/-- Canonical terminal tract morphism $F \to \mathbb{K}$ sending $0 \mapsto 0$ and $a \neq 0$ to
$1$. -/
noncomputable def TractHom.toKrasner (F : Type u) [Tract F] : TractHom F KrasnerTract where
  toMonoidWithZeroHom :=
    { toFun := toKrasnerFun
      map_zero' := by simp [toKrasnerFun]
      map_one' := by simp [toKrasnerFun]
      map_mul' := fun a b ↦ by
        rcases eq_or_ne a 0 with rfl | ha; · simp [toKrasnerFun]
        rcases eq_or_ne b 0 with rfl | hb; · simp [toKrasnerFun]
        simp [toKrasnerFun, ha, hb, mul_ne_zero ha hb] }
  map_nullIdeal' {x} hx := by
    change _ ∈ KrasnerTract.nullIdeal
    rw [KrasnerTract.mem_nullIdeal_iff, ← formalSumCard_eq_sum, formalSumCard_mapFormalSum]
    rcases eq_or_ne x 0 with rfl | hx0; · exact Or.inl rfl
    right
    have hne0 : formalSumCard x ≠ 0 := formalSumCard_eq_zero_iff.not.mpr hx0
    have hne1 : formalSumCard x ≠ 1 := fun h1 ↦ by
      obtain ⟨u, rfl⟩ := exists_single_of_formalSumCard_eq_one h1
      exact single_one_notMem_nullIdeal u hx
    omega

@[simp]
theorem TractHom.toKrasner_of_ne_zero {F : Type u} [Tract F] {a : F} (ha : a ≠ 0) :
    TractHom.toKrasner F a = 1 := by
  change toKrasnerFun a = 1
  simp [toKrasnerFun, ha]

/-- `KrasnerTract` is terminal in the category of tracts. -/
noncomputable instance TractHom.instUniqueToKrasner (F : Type u) [Tract F] :
    Unique (TractHom F KrasnerTract) where
  default := TractHom.toKrasner F
  uniq φ := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [TractHom.toKrasner_of_ne_zero ha]
      exact (KrasnerTract.eq_zero_or_eq_one (φ a)).resolve_left (φ.ne_zero_iff.mpr ha)

/-- Carrier of the tropical hyperfield $\mathbb{T} = \mathbb{R} \cup \{-\infty\}$ via
`WithZero (Multiplicative ℝ)`. -/
@[ext]
structure TropicalTract : Type where
  /-- Underlying value in `WithZero (Multiplicative ℝ)`. -/
  val : WithZero (Multiplicative ℝ)

namespace TropicalTract

/-- Embed $r \in \mathbb{R}$ as a nonzero element of `TropicalTract`. -/
def ofReal (r : ℝ) : TropicalTract := ⟨WithZero.exp r⟩

/-- Zero element ($-\infty$) of `TropicalTract`. -/
instance instZero : Zero TropicalTract := ⟨⟨0⟩⟩

/-- Multiplicative identity ($0 \in \mathbb{R}$) of `TropicalTract`. -/
instance instOne : One TropicalTract := ⟨⟨1⟩⟩

/-- Self-inverse negation $-x = x$ on `TropicalTract`. -/
instance instNeg : Neg TropicalTract := ⟨id⟩

/-- Multiplication on `TropicalTract`. -/
instance instMul : Mul TropicalTract := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Multiplicative inversion on `TropicalTract`. -/
instance instInv : Inv TropicalTract := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `TropicalTract`. -/
instance instDiv : Div TropicalTract := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

@[simp] theorem val_zero : (0 : TropicalTract).val = 0 := rfl

@[simp] theorem val_one : (1 : TropicalTract).val = 1 := rfl

@[simp] theorem neg_eq_self (x : TropicalTract) : -x = x := rfl

@[simp] theorem val_mul (x y : TropicalTract) : (x * y).val = x.val * y.val := rfl

@[simp] theorem val_inv (x : TropicalTract) : x⁻¹.val = x.val⁻¹ := rfl

@[simp] theorem val_div (x y : TropicalTract) : (x / y).val = x.val / y.val := rfl

@[simp] theorem ofReal_zero : ofReal 0 = 1 := by rfl

@[simp] theorem ofReal_add (r s : ℝ) : ofReal (r + s) = ofReal r * ofReal s := by rfl

@[simp] theorem ofReal_ne_zero (r : ℝ) : ofReal r ≠ 0 := fun h ↦
  WithZero.exp_ne_zero (congrArg val h)

/-- `ofReal` is injective. -/
theorem ofReal_injective : Function.Injective ofReal := fun _ _ h ↦
  WithZero.exp_injective (congrArg val h)

/-- Commutative group-with-zero structure on `TropicalTract`. -/
instance instCommGroupWithZero : CommGroupWithZero TropicalTract where
  mul_assoc a b c := by ext; exact mul_assoc a.val b.val c.val
  one_mul a := by ext; exact one_mul a.val
  mul_one a := by ext; exact mul_one a.val
  mul_comm a b := by ext; exact mul_comm a.val b.val
  zero_mul a := by ext; exact zero_mul a.val
  mul_zero a := by ext; exact mul_zero a.val
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩
  inv_zero := by ext; exact inv_zero
  mul_inv_cancel a ha := by ext; exact mul_inv_cancel₀ fun h ↦ ha (TropicalTract.ext h)
  div_eq_mul_inv a b := by ext; exact div_eq_mul_inv a.val b.val

/-- Unit of `TropicalTract` corresponding to $r \in \mathbb{R}$. -/
def unitOfReal (r : ℝ) : TropicalTractˣ where
  val := ofReal r
  inv := ofReal (-r)
  val_inv := by
    ext
    change WithZero.exp r * WithZero.exp (-r) = 1
    rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  inv_val := by
    ext
    change WithZero.exp (-r) * WithZero.exp r = 1
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

/-- Real value of a unit in `TropicalTractˣ`. -/
def unitVal (u : TropicalTractˣ) : ℝ := WithZero.log u.val.val

@[simp, grind =] theorem unitVal_unitOfReal (r : ℝ) : unitVal (unitOfReal r) = r := by rfl

@[simp, grind =]
theorem unitOfReal_unitVal (u : TropicalTractˣ) : unitOfReal (unitVal u) = u := by
  ext; exact WithZero.exp_log fun h ↦ u.ne_zero (TropicalTract.ext h)

/-- `unitVal` is injective on `TropicalTractˣ`. -/
theorem unitVal_injective : Function.Injective unitVal :=
  Function.LeftInverse.injective unitOfReal_unitVal

@[simp, grind =]
theorem unitVal_one : unitVal 1 = 0 := by
  simp [unitVal]

@[simp, grind =]
theorem unitVal_mul (u v : TropicalTractˣ) : unitVal (u * v) = unitVal u + unitVal v := by
  have hu : (u : TropicalTract).val ≠ 0 := fun h ↦ u.ne_zero (TropicalTract.ext h)
  have hv : (v : TropicalTract).val ≠ 0 := fun h ↦ v.ne_zero (TropicalTract.ext h)
  exact WithZero.log_mul hu hv

@[simp, grind =]
theorem unitVal_inv (u : TropicalTractˣ) : unitVal u⁻¹ = -unitVal u := by
  simp only [unitVal, Units.val_inv_eq_inv_val, val_inv, WithZero.log_inv]

/-- Null ideal $N_{\mathbb{T}} \trianglelefteq \mathbb{N}[\mathbb{T}^\times]$ where every support
element either occurs with multiplicity $\ge 2$ or is strictly dominated in $\mathbb{R}$. -/
noncomputable def nullIdeal : Ideal (MonoidAlgebra ℕ TropicalTractˣ) where
  carrier :=
    {x | ∀ u : TropicalTractˣ,
      x.coeff u ≠ 0 → 2 ≤ x.coeff u ∨ ∃ v : TropicalTractˣ, unitVal u < unitVal v ∧ x.coeff v ≠ 0}
  zero_mem' u hu := (hu rfl).elim
  add_mem' {x y} hx hy u hu := by
    change x.coeff u + y.coeff u ≠ 0 at hu
    change 2 ≤ x.coeff u + y.coeff u ∨
      ∃ v : TropicalTractˣ, unitVal u < unitVal v ∧ x.coeff v + y.coeff v ≠ 0
    rcases (by omega : x.coeff u ≠ 0 ∨ y.coeff u ≠ 0) with hxu | hyu
    · rcases hx u hxu with h2 | ⟨v, hlt, hxv⟩
      · left; omega
      · exact Or.inr ⟨v, hlt, by omega⟩
    · rcases hy u hyu with h2 | ⟨v, hlt, hyv⟩
      · left; omega
      · exact Or.inr ⟨v, hlt, by omega⟩
  smul_mem' z {x} hx := by
    simp only [smul_eq_mul]
    induction z using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul]; exact fun u hu ↦ (hu rfl).elim
    | add z₁ z₂ hz₁ hz₂ =>
      rw [add_mul]; intro u hu
      change (z₁ * x).coeff u + (z₂ * x).coeff u ≠ 0 at hu
      change 2 ≤ (z₁ * x).coeff u + (z₂ * x).coeff u ∨
        ∃ v : TropicalTractˣ, unitVal u < unitVal v ∧ (z₁ * x).coeff v + (z₂ * x).coeff v ≠ 0
      rcases (by omega : (z₁ * x).coeff u ≠ 0 ∨ (z₂ * x).coeff u ≠ 0) with h1 | h2
      · rcases hz₁ u h1 with hge | ⟨v, hlt, hv⟩
        · left; omega
        · exact Or.inr ⟨v, hlt, by omega⟩
      · rcases hz₂ u h2 with hge | ⟨v, hlt, hv⟩
        · left; omega
        · exact Or.inr ⟨v, hlt, by omega⟩
    | single w n =>
      intro u hu
      rw [MonoidAlgebra.coeff_single_mul_apply] at hu ⊢
      have hn : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ hu (by simp [hn0])
      rcases hx (w⁻¹ * u) (fun h0 ↦ hu (by simp [h0])) with h2 | ⟨v', hlt, hv'⟩
      · left; exact le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul hn h2)
      · right
        refine ⟨w * v', ?_, ?_⟩
        · rw [unitVal_mul, unitVal_inv] at hlt
          rw [unitVal_mul]
          linarith
        · rw [MonoidAlgebra.coeff_single_mul_apply, inv_mul_cancel_left]
          exact Nat.mul_ne_zero (by omega) hv'

private lemma mem_nullIdeal_iff_max_aux (x : MonoidAlgebra ℕ TropicalTractˣ) :
    x ∈ nullIdeal ↔
      x = 0 ∨
        ∃ u ∈ x.coeff.support,
          (∀ v ∈ x.coeff.support, unitVal v ≤ unitVal u) ∧ 2 ≤ x.coeff u := by
  constructor
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0; · exact Or.inl rfl
    right
    have hne : x.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun hc ↦ hx0 (MonoidAlgebra.coeff_injective hc)
    obtain ⟨u, hu_supp, hu_max⟩ :
        ∃ u ∈ x.coeff.support, ∀ v ∈ x.coeff.support, unitVal v ≤ unitVal u := by
      obtain ⟨u, hu, hru⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (x.coeff.support.image unitVal) (hne.image _))
      exact ⟨u, hu, fun v hv ↦ hru ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv)⟩
    refine ⟨u, hu_supp, hu_max, ?_⟩
    rcases hx u (Finsupp.mem_support_iff.mp hu_supp) with h2 | ⟨v, hlt, hv⟩
    · exact h2
    · linarith [hu_max v (Finsupp.mem_support_iff.mpr hv)]
  · rintro (rfl | ⟨umax, humax_supp, humax_le, h2⟩)
    · exact Ideal.zero_mem _
    · intro u hu
      by_cases heq : u = umax
      · subst heq; exact Or.inl h2
      · exact Or.inr ⟨umax, lt_of_le_of_ne (humax_le u (Finsupp.mem_support_iff.mpr hu))
          (unitVal_injective.ne heq), Finsupp.mem_support_iff.mp humax_supp⟩

end TropicalTract

/-- Tract structure with a null ideal on the tropical hyperfield $\mathbb{T}$. -/
noncomputable instance instTractTropical : Tract TropicalTract where
  nullIdeal := TropicalTract.nullIdeal
  add_neg_mem_nullIdeal a := by
    classical
    rw [TropicalTract.mem_nullIdeal_iff_max_aux, TropicalTract.neg_eq_self]
    rcases eq_or_ne a 0 with rfl | ha; · exact Or.inl (by simp)
    right
    let ua : TropicalTractˣ := Units.mk0 a ha
    have hsum : toFormalSum a + toFormalSum a = MonoidAlgebra.single ua 2 := by
      rw [toFormalSum_of_ne_zero ha, ← MonoidAlgebra.single_add]
    rw [hsum]
    refine ⟨ua, by simp, fun v hv ↦ ?_, by simp⟩
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
    split_ifs at hv with hvua
    · subst hvua; exact le_rfl
    · exact (hv rfl).elim
  eq_neg_of_add_mem_nullIdeal {a b} h := by
    classical
    rw [TropicalTract.neg_eq_self]
    by_contra hba
    change _ ∈ TropicalTract.nullIdeal at h
    rw [TropicalTract.mem_nullIdeal_iff_max_aux] at h
    rcases h with h0 | ⟨u, _, _, h2⟩
    · rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := hba
        have hc := congrArg (fun x ↦ x.coeff (Units.mk0 b hb)) h0
        simp [toFormalSum_of_ne_zero hb] at hc
      · have hc := congrArg (fun x ↦ x.coeff (Units.mk0 a ha)) h0
        rcases eq_or_ne b 0 with rfl | hb
        · simp [toFormalSum_of_ne_zero ha] at hc
        · rw [toFormalSum_of_ne_zero ha, toFormalSum_of_ne_zero hb,
            MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
            add_apply, Finsupp.single_eq_same] at hc
          simp only [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
          omega
    · have hle1 : (toFormalSum a + toFormalSum b).coeff u ≤ 1 := by
        rw [MonoidAlgebra.coeff_add, add_apply]
        rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
        · simp
        · rw [toFormalSum_zero, toFormalSum_of_ne_zero hb]
          simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_single, FunLike.coe_zero,
            Pi.zero_apply, Finsupp.single_apply]
          split_ifs <;> omega
        · rw [toFormalSum_of_ne_zero ha, toFormalSum_zero]
          simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_single, FunLike.coe_zero,
            Pi.zero_apply, Finsupp.single_apply]
          split_ifs <;> omega
        · rw [toFormalSum_of_ne_zero ha, toFormalSum_of_ne_zero hb]
          simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
          split_ifs with h1 h2
          · exfalso; exact hba (congrArg Units.val (h2.symm.trans h1))
          · omega
          · omega
          · omega
      omega

/-- Maximum-multiplicity characterization of the tropical null ideal $N_{\mathbb{T}}$. -/
theorem TropicalTract.mem_nullIdeal_iff_max_ge_two (x : MonoidAlgebra ℕ TropicalTractˣ) :
    x ∈ Tract.nullIdeal ↔
      x = 0 ∨
        ∃ u ∈ x.coeff.support,
          (∀ v ∈ x.coeff.support, unitVal v ≤ unitVal u) ∧ 2 ≤ x.coeff u :=
  TropicalTract.mem_nullIdeal_iff_max_aux x

/-- The tropical tract $\mathbb{T}$ is near-idempotent, witnessed by $0 \oplus 0 \oplus (-1)$. -/
theorem isNearIdempotent_tropical : Tract.IsNearIdempotent TropicalTract := by
  classical
  refine ⟨rfl, TropicalTract.unitOfReal (-1), ?_⟩
  rw [TropicalTract.mem_nullIdeal_iff_max_ge_two]
  right
  let w : TropicalTractˣ := TropicalTract.unitOfReal (-1)
  have hw1 : (1 : TropicalTractˣ) ≠ w := fun h ↦ by
    have hv := congrArg TropicalTract.unitVal h; norm_num [w] at hv
  have hsum :
      (1 : MonoidAlgebra ℕ TropicalTractˣ) + 1 + MonoidAlgebra.single w 1 =
        MonoidAlgebra.single 1 2 + MonoidAlgebra.single w 1 := by
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add]
    rfl
  rw [hsum]
  refine ⟨1, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
    split_ifs with h1
    · exact absurd h1 hw1
    · omega
  · rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.mem_support_iff, add_apply, Finsupp.single_apply, Finsupp.single_apply] at hv
    by_cases hv1 : v = 1
    · subst hv1; exact le_rfl
    · by_cases hvw : v = w
      · subst hvw; norm_num [w]
      · simp only [hv1, hvw, ↓reduceIte] at hv
        exact (hv rfl).elim
  · rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
    split_ifs <;> omega

/-- No tract morphism exists from $\mathbb{K}$ into any field tract `FieldTract K`. -/
theorem isEmpty_tractHom_krasner_fieldTract (K : Type u) [Field K] :
    IsEmpty (TractHom KrasnerTract (FieldTract K)) :=
  ⟨fun φ ↦ FieldTract.not_isNearIdempotent K (φ.isNearIdempotent isNearIdempotent_krasner)⟩

/-- No tract morphism exists from $\mathbb{T}$ into any field tract `FieldTract K`. -/
theorem isEmpty_tractHom_tropical_fieldTract (K : Type u) [Field K] :
    IsEmpty (TractHom TropicalTract (FieldTract K)) :=
  ⟨fun φ ↦ FieldTract.not_isNearIdempotent K (φ.isNearIdempotent isNearIdempotent_tropical)⟩

/-- The tropical tract $\mathbb{T}$ and the Krasner tract $\mathbb{K}$ are not isomorphic. -/
theorem isEmpty_tractEquiv_tropical_krasner :
    IsEmpty (TractEquiv TropicalTract KrasnerTract) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 : e (TropicalTract.ofReal 0) = 1 :=
    (KrasnerTract.eq_zero_or_eq_one _).resolve_left
      (e.toTractHom.ne_zero_iff.mpr (TropicalTract.ofReal_ne_zero 0))
  have h1 : e (TropicalTract.ofReal 1) = 1 :=
    (KrasnerTract.eq_zero_or_eq_one _).resolve_left
      (e.toTractHom.ne_zero_iff.mpr (TropicalTract.ofReal_ne_zero 1))
  have heq : (0 : ℝ) = 1 := TropicalTract.ofReal_injective (e.injective (h0.trans h1.symm))
  norm_num at heq

end Hyperstructure
