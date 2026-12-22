module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis

/-!
# Idealizers, Annihilators, and Multiplicative Power Filtrations of Non-Unital Subrings

This module develops ideal predicates, Ore–Robson idealizers, annihilator subrings, and the
shift-indexed multiplicative power filtration on `NonUnitalSubring R` over an associative
non-unital ring `R`:

1. Left, right, and two-sided ideal predicates (`NonUnitalSubring.IsLeftIdeal`,
   `NonUnitalSubring.IsRightIdeal`, `NonUnitalSubring.IsTwoSidedIdeal`), lattice and morphism
   permanence, pointwise additive join `A + B`, unitality dichotomy `(1 : R) ∈ A ↔ A = ⊤`, and
   quasiregular descent (`IsQuasiregular`).
2. Ore–Robson idealizers (`NonUnitalSubring.leftIdealizer`, `NonUnitalSubring.rightIdealizer`,
   `NonUnitalSubring.idealizer`), bundled trace ideal `NonUnitalSubring.idealizerTraceIdeal`
   (making `A.idealizer ⧸ A.idealizerTraceIdeal` a non-unital ring), and universal maximality.
3. Annihilator subrings (`NonUnitalSubring.leftAnnihilator`, `NonUnitalSubring.rightAnnihilator`,
   `NonUnitalSubring.biAnnihilator`), absorption, antitone Galois duality, stabilization,
   `closure` invariance, and `[NoZeroDivisors R]` dichotomy.
4. Product sets `NonUnitalSubring.prodSet`, tuple product `NonUnitalSubring.tupleProd`,
   shift-indexed powers `NonUnitalSubring.powSucc` ($A^{\langle n+1 \rangle}$), nilpotency
   `NonUnitalSubring.IsNilpotent`, idempotent vanishing, and the strict idealizer tower
   $\bot < N < \mathbb{I}(N) = B < \top$ with negative non-tautology witnesses in $M_2(\mathbb{Z})$.

## Main declarations

- `NonUnitalSubring.IsLeftIdeal`, `NonUnitalSubring.IsRightIdeal`,
  `NonUnitalSubring.IsTwoSidedIdeal`, `NonUnitalSubring.mem_sup_of_isLeftIdeal`,
  `NonUnitalSubring.IsLeftIdeal.one_mem_iff_eq_top`,
  `NonUnitalSubring.IsRightIdeal.isQuasiregular_coe_iff`
- `NonUnitalSubring.leftIdealizer`, `NonUnitalSubring.rightIdealizer`,
  `NonUnitalSubring.idealizer`, `NonUnitalSubring.idealizerTraceIdeal`,
  `NonUnitalSubring.forall_mul_mem_iff_le_idealizer`,
  `NonUnitalSubring.isTwoSidedIdeal_comap_subtype_iff_le_idealizer`
- `NonUnitalSubring.leftAnnihilator`, `NonUnitalSubring.rightAnnihilator`,
  `NonUnitalSubring.biAnnihilator`, `NonUnitalSubring.gc_leftAnnihilator_rightAnnihilator`,
  `NonUnitalSubring.leftAnnihilator_closure`,
  `NonUnitalSubring.subset_singleton_zero_or_leftAnnihilator_eq_bot`
- `NonUnitalSubring.prodSet`, `NonUnitalSubring.tupleProd`, `NonUnitalSubring.powSucc`,
  `NonUnitalSubring.IsNilpotent`, `NonUnitalSubring.mul_mem_powSucc_add`,
  `NonUnitalSubring.powSucc_eq_bot_iff_prodSet`, `NonUnitalSubring.powSucc_eq_bot_iff_ofFn_prod`,
  `NonUnitalSubring.IsNilpotent.eq_zero_of_isIdempotentElem`,
  `NonUnitalSubring.IsNilpotent.one_notMem`
- `Matrix.strictlyUpperTriangular2Int`, `Matrix.upperTriangular2Int`,
  `Matrix.powSucc_one_strictlyUpperTriangular2Int`,
  `Matrix.idealizer_strictlyUpperTriangular2Int`, `Matrix.bot_lt_strictlyUpperTriangular2Int`,
  `Matrix.strictlyUpperTriangular2Int_lt_idealizer`,
  `Matrix.idealizer_strictlyUpperTriangular2Int_lt_top`,
  `Matrix.not_isLeftIdeal_strictlyUpperTriangular2Int`,
  `Matrix.not_isRightIdeal_strictlyUpperTriangular2Int`,
  `Matrix.not_isTwoSidedIdeal_strictlyUpperTriangular2Int`,
  `Matrix.not_isNilpotent_upperTriangular2Int`

## References

* Amin Hosseini, others, *Characterization of Jordan centralizers and Jordan two-sided
  centralizers on triangular rings without assuming unity*, arXiv:2105.06450 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NonUnitalSubring

/-! ### One-sided and two-sided ideal predicates -/

section IdealPredicates
variable {R R' : Type*} [NonUnitalRing R] [NonUnitalRing R']

/-- A non-unital subring $A \subseteq R$ is a left ideal subring if $r x \in A$ for all $r \in R$
and $x \in A$. -/
def IsLeftIdeal (A : NonUnitalSubring R) : Prop := ∀ ⦃r x : R⦄, x ∈ A → r * x ∈ A

/-- Characterization of `NonUnitalSubring.IsLeftIdeal` by ambient left-multiplication closure. -/
@[grind =] theorem isLeftIdeal_iff {A : NonUnitalSubring R} :
    A.IsLeftIdeal ↔ ∀ ⦃r x : R⦄, x ∈ A → r * x ∈ A := Iff.rfl

/-- A non-unital subring $A \subseteq R$ is a right ideal subring if $x r \in A$ for all $r \in R$
and $x \in A$. -/
def IsRightIdeal (A : NonUnitalSubring R) : Prop := ∀ ⦃r x : R⦄, x ∈ A → x * r ∈ A

/-- Characterization of `NonUnitalSubring.IsRightIdeal` by ambient right-multiplication closure. -/
@[grind =] theorem isRightIdeal_iff {A : NonUnitalSubring R} :
    A.IsRightIdeal ↔ ∀ ⦃r x : R⦄, x ∈ A → x * r ∈ A := Iff.rfl

/-- A non-unital subring $A \subseteq R$ is a two-sided ideal subring if it is both a left ideal
subring and a right ideal subring of $R$. -/
def IsTwoSidedIdeal (A : NonUnitalSubring R) : Prop := A.IsLeftIdeal ∧ A.IsRightIdeal

/-- A non-unital subring is a two-sided ideal subring if and only if it is both a left ideal
subring and a right ideal subring. -/
@[simp, grind =] theorem isTwoSidedIdeal_iff {A : NonUnitalSubring R} :
    A.IsTwoSidedIdeal ↔ A.IsLeftIdeal ∧ A.IsRightIdeal := Iff.rfl

/-- Left multiplication by any ambient ring element preserves a left ideal subring. -/
theorem IsLeftIdeal.mul_mem_left {A : NonUnitalSubring R} (hA : A.IsLeftIdeal) (r : R) {x : R}
    (hx : x ∈ A) : r * x ∈ A := hA hx

/-- Right multiplication by any ambient ring element preserves a right ideal subring. -/
theorem IsRightIdeal.mul_mem_right {A : NonUnitalSubring R} (hA : A.IsRightIdeal) (r : R) {x : R}
    (hx : x ∈ A) : x * r ∈ A := hA hx

/-- Every two-sided ideal subring is a left ideal subring. -/
theorem IsTwoSidedIdeal.isLeftIdeal {A : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal) :
    A.IsLeftIdeal := hA.1

/-- Every two-sided ideal subring is a right ideal subring. -/
theorem IsTwoSidedIdeal.isRightIdeal {A : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal) :
    A.IsRightIdeal := hA.2

/-- The zero non-unital subring $\bot = \{0\}$ is a left ideal subring. -/
theorem isLeftIdeal_bot : (⊥ : NonUnitalSubring R).IsLeftIdeal :=
  fun r _ hx ↦ mem_bot.mpr ((mem_bot.mp hx).symm ▸ mul_zero r)

/-- The zero non-unital subring $\bot = \{0\}$ is a right ideal subring. -/
theorem isRightIdeal_bot : (⊥ : NonUnitalSubring R).IsRightIdeal :=
  fun r _ hx ↦ mem_bot.mpr ((mem_bot.mp hx).symm ▸ zero_mul r)

/-- The zero non-unital subring $\bot = \{0\}$ is a two-sided ideal subring. -/
theorem isTwoSidedIdeal_bot : (⊥ : NonUnitalSubring R).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_bot, isRightIdeal_bot⟩

/-- The whole ambient non-unital subring $\top = R$ is a left ideal subring. -/
theorem isLeftIdeal_top : (⊤ : NonUnitalSubring R).IsLeftIdeal := fun _ _ _ ↦ mem_top _

/-- The whole ambient non-unital subring $\top = R$ is a right ideal subring. -/
theorem isRightIdeal_top : (⊤ : NonUnitalSubring R).IsRightIdeal := fun _ _ _ ↦ mem_top _

/-- The whole ambient non-unital subring $\top = R$ is a two-sided ideal subring. -/
theorem isTwoSidedIdeal_top : (⊤ : NonUnitalSubring R).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_top, isRightIdeal_top⟩

/-- Binary intersection preserves left ideal subrings. -/
theorem IsLeftIdeal.inf {A B : NonUnitalSubring R} (hA : A.IsLeftIdeal) (hB : B.IsLeftIdeal) :
    (A ⊓ B).IsLeftIdeal := fun _ _ hx ↦ ⟨hA hx.1, hB hx.2⟩

/-- Binary intersection preserves right ideal subrings. -/
theorem IsRightIdeal.inf {A B : NonUnitalSubring R} (hA : A.IsRightIdeal) (hB : B.IsRightIdeal) :
    (A ⊓ B).IsRightIdeal := fun _ _ hx ↦ ⟨hA hx.1, hB hx.2⟩

/-- Binary intersection preserves two-sided ideal subrings. -/
theorem IsTwoSidedIdeal.inf {A B : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal)
    (hB : B.IsTwoSidedIdeal) : (A ⊓ B).IsTwoSidedIdeal := ⟨hA.1.inf hB.1, hA.2.inf hB.2⟩

/-- Arbitrary set-family infimum preserves left ideal subrings. -/
theorem isLeftIdeal_sInf {S : Set (NonUnitalSubring R)} (hS : ∀ A ∈ S, A.IsLeftIdeal) :
    (sInf S).IsLeftIdeal := fun _ _ hx ↦ mem_sInf.mpr fun A hAS ↦ hS A hAS (mem_sInf.mp hx A hAS)

/-- Arbitrary set-family infimum preserves right ideal subrings. -/
theorem isRightIdeal_sInf {S : Set (NonUnitalSubring R)} (hS : ∀ A ∈ S, A.IsRightIdeal) :
    (sInf S).IsRightIdeal := fun _ _ hx ↦ mem_sInf.mpr fun A hAS ↦ hS A hAS (mem_sInf.mp hx A hAS)

/-- Arbitrary set-family infimum preserves two-sided ideal subrings. -/
theorem isTwoSidedIdeal_sInf {S : Set (NonUnitalSubring R)} (hS : ∀ A ∈ S, A.IsTwoSidedIdeal) :
    (sInf S).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_sInf fun A hA ↦ (hS A hA).1, isRightIdeal_sInf fun A hA ↦ (hS A hA).2⟩

/-- Arbitrary indexed infimum preserves left ideal subrings. -/
theorem isLeftIdeal_iInf {ι : Sort*} {f : ι → NonUnitalSubring R} (hf : ∀ i, (f i).IsLeftIdeal) :
    (⨅ i, f i).IsLeftIdeal := fun _ _ hx ↦ mem_iInf.mpr fun i ↦ hf i (mem_iInf.mp hx i)

/-- Arbitrary indexed infimum preserves right ideal subrings. -/
theorem isRightIdeal_iInf {ι : Sort*} {f : ι → NonUnitalSubring R} (hf : ∀ i, (f i).IsRightIdeal) :
    (⨅ i, f i).IsRightIdeal := fun _ _ hx ↦ mem_iInf.mpr fun i ↦ hf i (mem_iInf.mp hx i)

/-- Arbitrary indexed infimum preserves two-sided ideal subrings. -/
theorem isTwoSidedIdeal_iInf {ι : Sort*} {f : ι → NonUnitalSubring R}
    (hf : ∀ i, (f i).IsTwoSidedIdeal) : (⨅ i, f i).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_iInf fun i ↦ (hf i).1, isRightIdeal_iInf fun i ↦ (hf i).2⟩

private lemma sup_eq_of_carrier_addSum {A B S : NonUnitalSubring R}
    (hS : (S : Set R) = {x | ∃ a ∈ A, ∃ b ∈ B, a + b = x}) : A ⊔ B = S := by
  refine le_antisymm (sup_le (fun a ha ↦ ?_) (fun b hb ↦ ?_)) fun x hx ↦ ?_
  · rw [← SetLike.mem_coe, hS]; exact ⟨a, ha, 0, B.zero_mem, add_zero a⟩
  · rw [← SetLike.mem_coe, hS]; exact ⟨0, A.zero_mem, b, hb, zero_add b⟩
  · rw [← SetLike.mem_coe, hS] at hx; obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact (A ⊔ B).add_mem ((le_sup_left : A ≤ A ⊔ B) ha) ((le_sup_right : B ≤ A ⊔ B) hb)

/-- When $A$ and $B$ are left ideal subrings of $R$, their join $A \sqcup B$ in
`NonUnitalSubring R` has underlying set equal to the pointwise additive sum $A + B$. -/
theorem mem_sup_of_isLeftIdeal {A B : NonUnitalSubring R} (hA : A.IsLeftIdeal)
    (hB : B.IsLeftIdeal) {x : R} : x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  let S : NonUnitalSubring R := NonUnitalSubring.mk' {y | ∃ a ∈ A, ∃ b ∈ B, a + b = y}
    { carrier := {y | ∃ a ∈ A, ∃ b ∈ B, a + b = y}
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂ + b₁ * a₂, A.add_mem (A.mul_mem ha₁ ha₂) (hA ha₂),
          a₁ * b₂ + b₁ * b₂, B.add_mem (hB hb₂) (B.mul_mem hb₁ hb₂),
          by rw [add_mul, mul_add, mul_add]; abel⟩ }
    (A.toAddSubgroup ⊔ B.toAddSubgroup) rfl (Set.ext fun _ ↦ AddSubgroup.mem_sup)
  rw [sup_eq_of_carrier_addSum (S := S) rfl]; rfl

/-- Binary join preserves left ideal subrings. -/
theorem IsLeftIdeal.sup {A B : NonUnitalSubring R} (hA : A.IsLeftIdeal) (hB : B.IsLeftIdeal) :
    (A ⊔ B).IsLeftIdeal := by
  intro r x hx; obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_of_isLeftIdeal hA hB).mp hx
  exact (mem_sup_of_isLeftIdeal hA hB).mpr ⟨r * a, hA ha, r * b, hB hb, (mul_add r a b).symm⟩

/-- When $A$ and $B$ are right ideal subrings of $R$, their join $A \sqcup B$ in
`NonUnitalSubring R` has underlying set equal to the pointwise additive sum $A + B$. -/
theorem mem_sup_of_isRightIdeal {A B : NonUnitalSubring R} (hA : A.IsRightIdeal)
    (hB : B.IsRightIdeal) {x : R} : x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  let S : NonUnitalSubring R := NonUnitalSubring.mk' {y | ∃ a ∈ A, ∃ b ∈ B, a + b = y}
    { carrier := {y | ∃ a ∈ A, ∃ b ∈ B, a + b = y}
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂ + a₁ * b₂, A.add_mem (A.mul_mem ha₁ ha₂) (hA ha₁),
          b₁ * a₂ + b₁ * b₂, B.add_mem (hB hb₁) (B.mul_mem hb₁ hb₂),
          by rw [add_mul, mul_add, mul_add]⟩ }
    (A.toAddSubgroup ⊔ B.toAddSubgroup) rfl (Set.ext fun _ ↦ AddSubgroup.mem_sup)
  rw [sup_eq_of_carrier_addSum (S := S) rfl]; rfl

/-- Binary join preserves right ideal subrings. -/
theorem IsRightIdeal.sup {A B : NonUnitalSubring R} (hA : A.IsRightIdeal) (hB : B.IsRightIdeal) :
    (A ⊔ B).IsRightIdeal := by
  intro r x hx; obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_of_isRightIdeal hA hB).mp hx
  exact (mem_sup_of_isRightIdeal hA hB).mpr ⟨a * r, hA ha, b * r, hB hb, (add_mul a b r).symm⟩

/-- When $A$ and $B$ are two-sided ideal subrings of $R$, their join $A \sqcup B$ has underlying
set equal to the pointwise additive sum $A + B$. -/
theorem mem_sup_of_isTwoSidedIdeal {A B : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal)
    (hB : B.IsTwoSidedIdeal) {x : R} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := mem_sup_of_isLeftIdeal hA.1 hB.1

/-- Binary join preserves two-sided ideal subrings. -/
theorem IsTwoSidedIdeal.sup {A B : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal)
    (hB : B.IsTwoSidedIdeal) : (A ⊔ B).IsTwoSidedIdeal := ⟨hA.1.sup hB.1, hA.2.sup hB.2⟩

/-- Preimage along an arbitrary non-unital ring homomorphism preserves left ideal subrings. -/
theorem IsLeftIdeal.comap {B : NonUnitalSubring R'} (hB : B.IsLeftIdeal) (f : R →ₙ+* R') :
    (B.comap f).IsLeftIdeal := fun r x hx ↦ mem_comap.mpr (map_mul f r x ▸ hB (mem_comap.mp hx))

/-- Preimage along an arbitrary non-unital ring homomorphism preserves right ideal subrings. -/
theorem IsRightIdeal.comap {B : NonUnitalSubring R'} (hB : B.IsRightIdeal) (f : R →ₙ+* R') :
    (B.comap f).IsRightIdeal := fun r x hx ↦ mem_comap.mpr (map_mul f x r ▸ hB (mem_comap.mp hx))

/-- Preimage along an arbitrary non-unital ring homomorphism preserves two-sided ideal subrings. -/
theorem IsTwoSidedIdeal.comap {B : NonUnitalSubring R'} (hB : B.IsTwoSidedIdeal) (f : R →ₙ+* R') :
    (B.comap f).IsTwoSidedIdeal := ⟨hB.1.comap f, hB.2.comap f⟩

/-- Image along a surjective non-unital ring homomorphism preserves left ideal subrings. -/
theorem IsLeftIdeal.map_of_surjective {A : NonUnitalSubring R} (hA : A.IsLeftIdeal)
    {f : R →ₙ+* R'} (hf : Function.Surjective f) : (A.map f).IsLeftIdeal := by
  rintro r' _ ⟨a, ha, rfl⟩; obtain ⟨r, rfl⟩ := hf r'; exact ⟨r * a, hA ha, map_mul f r a⟩

/-- Image along a surjective non-unital ring homomorphism preserves right ideal subrings. -/
theorem IsRightIdeal.map_of_surjective {A : NonUnitalSubring R} (hA : A.IsRightIdeal)
    {f : R →ₙ+* R'} (hf : Function.Surjective f) : (A.map f).IsRightIdeal := by
  rintro r' _ ⟨a, ha, rfl⟩; obtain ⟨r, rfl⟩ := hf r'; exact ⟨a * r, hA ha, map_mul f a r⟩

/-- Image along a surjective non-unital ring homomorphism preserves two-sided ideal subrings. -/
theorem IsTwoSidedIdeal.map_of_surjective {A : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal)
    {f : R →ₙ+* R'} (hf : Function.Surjective f) : (A.map f).IsTwoSidedIdeal :=
  ⟨hA.1.map_of_surjective hf, hA.2.map_of_surjective hf⟩

/-- Quasiregularity of an element $x \in A$ in a right ideal subring $A \subseteq R$ coincides
with quasiregularity of $x$ in the ambient non-unital ring $R$. -/
theorem IsRightIdeal.isQuasiregular_coe_iff {A : NonUnitalSubring R} (hA : A.IsRightIdeal) {x : A} :
    IsQuasiregular (x : R) ↔ IsQuasiregular x :=
  NonUnitalSubringClass.isQuasiregular_coe_iff fun b {_} hy ↦ hA (r := b) hy
end IdealPredicates

section UnitalIdealPredicates
variable {R : Type*} [Ring R]

/-- In a unital ring $R$, a left ideal subring $A \subseteq R$ contains $1$ if and only if
$A = \top$. -/
theorem IsLeftIdeal.one_mem_iff_eq_top {A : NonUnitalSubring R} (hA : A.IsLeftIdeal) :
    (1 : R) ∈ A ↔ A = ⊤ :=
  ⟨fun h1 ↦ (eq_top_iff' A).mpr fun r ↦ by simpa only [mul_one] using hA (r := r) h1,
    fun htop ↦ htop ▸ mem_top 1⟩

/-- In a unital ring $R$, a right ideal subring $A \subseteq R$ contains $1$ if and only if
$A = \top$. -/
theorem IsRightIdeal.one_mem_iff_eq_top {A : NonUnitalSubring R} (hA : A.IsRightIdeal) :
    (1 : R) ∈ A ↔ A = ⊤ :=
  ⟨fun h1 ↦ (eq_top_iff' A).mpr fun r ↦ by simpa only [one_mul] using hA (r := r) h1,
    fun htop ↦ htop ▸ mem_top 1⟩

/-- In a unital ring $R$, a two-sided ideal subring $A \subseteq R$ contains $1$ if and only if
$A = \top$. -/
theorem IsTwoSidedIdeal.one_mem_iff_eq_top {A : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal) :
    (1 : R) ∈ A ↔ A = ⊤ := hA.1.one_mem_iff_eq_top
end UnitalIdealPredicates

/-! ### Ore–Robson left, right, and two-sided idealizers -/

section Idealizer
variable {R : Type*} [NonUnitalRing R]

/-- The Ore–Robson left idealizer $\mathbb{I}_{\mathrm{L}}(A) = \{r \in R \mid \forall x \in A,\,
r x \in A\}$ of a non-unital subring $A \subseteq R$. -/
def leftIdealizer (A : NonUnitalSubring R) : NonUnitalSubring R where
  carrier := {r : R | ∀ x ∈ A, r * x ∈ A}
  zero_mem' _ _ := by rw [zero_mul]; exact A.zero_mem
  add_mem' {r₁ r₂} h₁ h₂ x hx := by rw [add_mul]; exact A.add_mem (h₁ x hx) (h₂ x hx)
  neg_mem' {r} hr x hx := by rw [neg_mul]; exact A.neg_mem (hr x hx)
  mul_mem' {r₁ r₂} h₁ h₂ x hx := by rw [mul_assoc]; exact h₁ (r₂ * x) (h₂ x hx)

/-- The carrier set of `A.leftIdealizer` is `{r : R | ∀ x ∈ A, r * x ∈ A}`. -/
theorem leftIdealizer_def (A : NonUnitalSubring R) :
    (A.leftIdealizer : Set R) = {r : R | ∀ x ∈ A, r * x ∈ A} := rfl

/-- An element `r : R` belongs to `A.leftIdealizer` if and only if `r * x ∈ A` for every `x ∈ A`. -/
@[grind =] theorem mem_leftIdealizer_iff {A : NonUnitalSubring R} {r : R} :
    r ∈ A.leftIdealizer ↔ ∀ x ∈ A, r * x ∈ A := Iff.rfl

/-- The Ore–Robson right idealizer $\mathbb{I}_{\mathrm{R}}(A) = \{r \in R \mid \forall x \in A,\,
x r \in A\}$ of a non-unital subring $A \subseteq R$. -/
def rightIdealizer (A : NonUnitalSubring R) : NonUnitalSubring R where
  carrier := {r : R | ∀ x ∈ A, x * r ∈ A}
  zero_mem' _ _ := by rw [mul_zero]; exact A.zero_mem
  add_mem' {r₁ r₂} h₁ h₂ x hx := by rw [mul_add]; exact A.add_mem (h₁ x hx) (h₂ x hx)
  neg_mem' {r} hr x hx := by rw [mul_neg]; exact A.neg_mem (hr x hx)
  mul_mem' {r₁ r₂} h₁ h₂ x hx := by rw [← mul_assoc]; exact h₂ (x * r₁) (h₁ x hx)

/-- The carrier set of `A.rightIdealizer` is `{r : R | ∀ x ∈ A, x * r ∈ A}`. -/
theorem rightIdealizer_def (A : NonUnitalSubring R) :
    (A.rightIdealizer : Set R) = {r : R | ∀ x ∈ A, x * r ∈ A} := rfl

/-- An element `r : R` belongs to `A.rightIdealizer` if and only if `x * r ∈ A` for
every `x ∈ A`. -/
@[grind =] theorem mem_rightIdealizer_iff {A : NonUnitalSubring R} {r : R} :
    r ∈ A.rightIdealizer ↔ ∀ x ∈ A, x * r ∈ A := Iff.rfl

/-- The Ore–Robson two-sided idealizer $\mathbb{I}(A) = \mathbb{I}_{\mathrm{L}}(A) \cap
\mathbb{I}_{\mathrm{R}}(A)$ of a non-unital subring $A \subseteq R$. -/
def idealizer (A : NonUnitalSubring R) : NonUnitalSubring R := A.leftIdealizer ⊓ A.rightIdealizer

/-- Unfolding equation expressing `A.idealizer` as `A.leftIdealizer ⊓ A.rightIdealizer`. -/
theorem idealizer_def (A : NonUnitalSubring R) :
    A.idealizer = A.leftIdealizer ⊓ A.rightIdealizer := rfl

/-- An element `r : R` belongs to `A.idealizer` if and only if `r * x ∈ A` and `x * r ∈ A` for
every `x ∈ A`. -/
@[grind =] theorem mem_idealizer_iff {A : NonUnitalSubring R} {r : R} :
    r ∈ A.idealizer ↔ ∀ x ∈ A, r * x ∈ A ∧ x * r ∈ A := by
  rw [idealizer_def, mem_inf, mem_leftIdealizer_iff, mem_rightIdealizer_iff, ← forall_and]
  exact forall_congr' fun x ↦ ⟨fun h hx ↦ ⟨h.1 hx, h.2 hx⟩, fun h ↦ ⟨fun hx ↦ (h hx).1,
    fun hx ↦ (h hx).2⟩⟩

/-- Every non-unital subring is contained in its left idealizer. -/
theorem le_leftIdealizer (A : NonUnitalSubring R) : A ≤ A.leftIdealizer :=
  fun _ ha _ hx ↦ A.mul_mem ha hx

/-- Every non-unital subring is contained in its right idealizer. -/
theorem le_rightIdealizer (A : NonUnitalSubring R) : A ≤ A.rightIdealizer :=
  fun _ ha _ hx ↦ A.mul_mem hx ha

/-- Every non-unital subring is contained in its two-sided idealizer. -/
theorem le_idealizer (A : NonUnitalSubring R) : A ≤ A.idealizer :=
  le_inf A.le_leftIdealizer A.le_rightIdealizer

/-- The left idealizer of $A$ equals $\top$ if and only if $A$ is a left ideal subring of $R$. -/
@[simp] theorem leftIdealizer_eq_top_iff {A : NonUnitalSubring R} :
    A.leftIdealizer = ⊤ ↔ A.IsLeftIdeal := by
  rw [eq_top_iff', isLeftIdeal_iff]; exact ⟨fun h r x hx ↦ h r x hx, fun h r x hx ↦ h hx⟩

/-- The right idealizer of $A$ equals $\top$ if and only if $A$ is a right ideal subring of $R$. -/
@[simp] theorem rightIdealizer_eq_top_iff {A : NonUnitalSubring R} :
    A.rightIdealizer = ⊤ ↔ A.IsRightIdeal := by
  rw [eq_top_iff', isRightIdeal_iff]; exact ⟨fun h r x hx ↦ h r x hx, fun h r x hx ↦ h hx⟩

/-- The two-sided idealizer of $A$ equals $\top$ if and only if $A$ is a two-sided ideal subring
of $R$. -/
@[simp] theorem idealizer_eq_top_iff {A : NonUnitalSubring R} :
    A.idealizer = ⊤ ↔ A.IsTwoSidedIdeal := by
  rw [idealizer_def, inf_eq_top_iff, leftIdealizer_eq_top_iff, rightIdealizer_eq_top_iff,
    isTwoSidedIdeal_iff]

/-- The bundled two-sided trace ideal representing $A$ inside its idealizer $A.\mathrm{idealizer}$,
so that the quotient $A.\mathrm{idealizer} \mathbin{\unicode{x29F8}} A.\mathrm{idealizerTraceIdeal}$
inherits a canonical associative non-unital ring structure. -/
def idealizerTraceIdeal (A : NonUnitalSubring R) : TwoSidedIdeal A.idealizer :=
  TwoSidedIdeal.mk' {x : A.idealizer | (x : R) ∈ A} A.zero_mem
    (fun hx hy ↦ A.add_mem hx hy) (fun hx ↦ A.neg_mem hx)
    (fun {r x} hx ↦ (mem_idealizer_iff.mp r.property (x : R) hx).1)
    (fun {x r} hx ↦ (mem_idealizer_iff.mp r.property (x : R) hx).2)

/-- The carrier set of `A.idealizerTraceIdeal` is `{x : A.idealizer | (x : R) ∈ A}`. -/
theorem idealizerTraceIdeal_def (A : NonUnitalSubring R) :
    (A.idealizerTraceIdeal : Set A.idealizer) = {x : A.idealizer | (x : R) ∈ A} := by
  simp [idealizerTraceIdeal]

/-- An element `x : A.idealizer` belongs to `A.idealizerTraceIdeal` if and only if `(x : R) ∈ A`. -/
@[simp, grind =] theorem mem_idealizerTraceIdeal_iff {A : NonUnitalSubring R} {x : A.idealizer} :
    x ∈ A.idealizerTraceIdeal ↔ (x : R) ∈ A := by simp [idealizerTraceIdeal]

/-- Viewed inside $A.\mathrm{idealizer}$ via pullback along the subtype inclusion, $A$ is a
two-sided ideal subring of $A.\mathrm{idealizer}$. -/
theorem isTwoSidedIdeal_comap_subtype_idealizer (A : NonUnitalSubring R) :
    (A.comap (NonUnitalSubringClass.subtype A.idealizer)).IsTwoSidedIdeal :=
  ⟨fun {r _} hx ↦ (mem_idealizer_iff.mp r.property _ hx).1,
    fun {r _} hx ↦ (mem_idealizer_iff.mp r.property _ hx).2⟩

/-- Universal maximality of the Ore–Robson idealizer (bundled subring form): for any non-unital
subring $B \subseteq R$ with $A \le B$, the pullback of $A$ to $B$ is a two-sided ideal subring of
$B$ if and only if $B \le A.\mathrm{idealizer}$. -/
theorem isTwoSidedIdeal_comap_subtype_iff_le_idealizer {A B : NonUnitalSubring R} (hAB : A ≤ B) :
    (A.comap (NonUnitalSubringClass.subtype B)).IsTwoSidedIdeal ↔ B ≤ A.idealizer := by
  refine ⟨fun hB b hb ↦ mem_idealizer_iff.mpr fun x hx ↦ ?_, fun hBI ↦ ?_⟩
  · exact ⟨hB.1 (r := ⟨b, hb⟩) (x := ⟨x, hAB hx⟩) hx, hB.2 (r := ⟨b, hb⟩) (x := ⟨x, hAB hx⟩) hx⟩
  · exact ⟨fun {b x} hx ↦ (mem_idealizer_iff.mp (hBI b.property) x hx).1,
      fun {b x} hx ↦ (mem_idealizer_iff.mp (hBI b.property) x hx).2⟩

/-- Universal maximality of the Ore–Robson idealizer (elementwise form): for any non-unital subring
$B \subseteq R$ containing $A$, $A$ absorbs multiplication by all elements of $B$ on both sides if
and only if $B \le A.\mathrm{idealizer}$. -/
theorem forall_mul_mem_iff_le_idealizer {A B : NonUnitalSubring R} (hAB : A ≤ B) :
    (∀ b ∈ B, ∀ x ∈ A, b * x ∈ A ∧ x * b ∈ A) ↔ B ≤ A.idealizer := by
  rw [← isTwoSidedIdeal_comap_subtype_iff_le_idealizer hAB, isTwoSidedIdeal_iff,
    isLeftIdeal_iff, isRightIdeal_iff]
  exact ⟨fun h ↦ ⟨fun {b x} hx ↦ (h b.val b.property x.val hx).1,
    fun {b x} hx ↦ (h b.val b.property x.val hx).2⟩,
    fun h b hb x hx ↦ ⟨h.1 (r := ⟨b, hb⟩) (x := ⟨x, hAB hx⟩) hx,
      h.2 (r := ⟨b, hb⟩) (x := ⟨x, hAB hx⟩) hx⟩⟩
end Idealizer

section UnitalIdealizer
variable {R : Type*} [Ring R]

/-- In a unital ring $R$, $1$ belongs to the left idealizer of every non-unital subring. -/
theorem one_mem_leftIdealizer (A : NonUnitalSubring R) : (1 : R) ∈ A.leftIdealizer :=
  fun _ hx ↦ by simpa only [one_mul] using hx

/-- In a unital ring $R$, $1$ belongs to the right idealizer of every non-unital subring. -/
theorem one_mem_rightIdealizer (A : NonUnitalSubring R) : (1 : R) ∈ A.rightIdealizer :=
  fun _ hx ↦ by simpa only [mul_one] using hx

/-- In a unital ring $R$, $1$ belongs to the two-sided idealizer of every non-unital subring. -/
theorem one_mem_idealizer (A : NonUnitalSubring R) : (1 : R) ∈ A.idealizer :=
  mem_idealizer_iff.mpr fun _ hx ↦ by simpa only [one_mul, mul_one, and_self] using hx
end UnitalIdealizer

/-! ### Left, right, and two-sided annihilator subrings -/

section Annihilators
variable {R : Type*} [NonUnitalRing R]

/-- The left annihilator $\mathrm{ann}_{\mathrm{L}}(s) = \{r \in R \mid \forall x \in s,\,
r x = 0\}$ of a subset $s \subseteq R$, as a non-unital subring of $R$. -/
def leftAnnihilator (s : Set R) : NonUnitalSubring R where
  carrier := {r : R | ∀ x ∈ s, r * x = 0}
  zero_mem' x _ := zero_mul x
  add_mem' {r₁ r₂} h₁ h₂ x hx := by rw [add_mul, h₁ x hx, h₂ x hx, add_zero]
  neg_mem' {r} hr x hx := by rw [neg_mul, hr x hx, neg_zero]
  mul_mem' {r₁ r₂} _ h₂ x hx := by rw [mul_assoc, h₂ x hx, mul_zero]

/-- The carrier set of `leftAnnihilator s` is `{r : R | ∀ x ∈ s, r * x = 0}`. -/
theorem leftAnnihilator_def (s : Set R) :
    (leftAnnihilator s : Set R) = {r : R | ∀ x ∈ s, r * x = 0} := rfl

/-- An element `r : R` belongs to `leftAnnihilator s` if and only if `r * x = 0` for all `x ∈ s`. -/
@[grind =] theorem mem_leftAnnihilator_iff {s : Set R} {r : R} :
    r ∈ leftAnnihilator s ↔ ∀ x ∈ s, r * x = 0 := Iff.rfl

/-- The right annihilator $\mathrm{ann}_{\mathrm{R}}(s) = \{r \in R \mid \forall x \in s,\,
x r = 0\}$ of a subset $s \subseteq R$, as a non-unital subring of $R$. -/
def rightAnnihilator (s : Set R) : NonUnitalSubring R where
  carrier := {r : R | ∀ x ∈ s, x * r = 0}
  zero_mem' x _ := mul_zero x
  add_mem' {r₁ r₂} h₁ h₂ x hx := by rw [mul_add, h₁ x hx, h₂ x hx, add_zero]
  neg_mem' {r} hr x hx := by rw [mul_neg, hr x hx, neg_zero]
  mul_mem' {r₁ r₂} h₁ _ x hx := by rw [← mul_assoc, h₁ x hx, zero_mul]

/-- The carrier set of `rightAnnihilator s` is `{r : R | ∀ x ∈ s, x * r = 0}`. -/
theorem rightAnnihilator_def (s : Set R) :
    (rightAnnihilator s : Set R) = {r : R | ∀ x ∈ s, x * r = 0} := rfl

/-- An element `r : R` belongs to `rightAnnihilator s` if and only if `x * r = 0` for
all `x ∈ s`. -/
@[grind =] theorem mem_rightAnnihilator_iff {s : Set R} {r : R} :
    r ∈ rightAnnihilator s ↔ ∀ x ∈ s, x * r = 0 := Iff.rfl

/-- The two-sided annihilator $\mathrm{ann}(s) = \mathrm{ann}_{\mathrm{L}}(s) \cap
\mathrm{ann}_{\mathrm{R}}(s)$ of a subset $s \subseteq R$. -/
def biAnnihilator (s : Set R) : NonUnitalSubring R := leftAnnihilator s ⊓ rightAnnihilator s

/-- Unfolding equation expressing `biAnnihilator s` as `leftAnnihilator s ⊓ rightAnnihilator s`. -/
theorem biAnnihilator_def (s : Set R) :
    biAnnihilator s = leftAnnihilator s ⊓ rightAnnihilator s := rfl

/-- An element `r : R` belongs to `biAnnihilator s` if and only if `r * x = 0` and `x * r = 0` for
every `x ∈ s`. -/
@[grind =] theorem mem_biAnnihilator_iff {s : Set R} {r : R} :
    r ∈ biAnnihilator s ↔ ∀ x ∈ s, r * x = 0 ∧ x * r = 0 := by
  rw [biAnnihilator_def, mem_inf, mem_leftAnnihilator_iff, mem_rightAnnihilator_iff, ← forall_and]
  exact forall_congr' fun x ↦ ⟨fun h hx ↦ ⟨h.1 hx, h.2 hx⟩, fun h ↦ ⟨fun hx ↦ (h hx).1,
    fun hx ↦ (h hx).2⟩⟩

/-- The left annihilator of the empty set is `⊤`. -/
@[simp] theorem leftAnnihilator_empty : leftAnnihilator (∅ : Set R) = ⊤ := by
  ext r; simp [mem_leftAnnihilator_iff]

/-- The right annihilator of the empty set is `⊤`. -/
@[simp] theorem rightAnnihilator_empty : rightAnnihilator (∅ : Set R) = ⊤ := by
  ext r; simp [mem_rightAnnihilator_iff]

/-- The two-sided annihilator of the empty set is `⊤`. -/
@[simp] theorem biAnnihilator_empty : biAnnihilator (∅ : Set R) = ⊤ := by simp [biAnnihilator_def]

/-- The left annihilator of `{0}` is `⊤`. -/
@[simp] theorem leftAnnihilator_singleton_zero : leftAnnihilator ({0} : Set R) = ⊤ := by
  ext r; simp [mem_leftAnnihilator_iff]

/-- The right annihilator of `{0}` is `⊤`. -/
@[simp] theorem rightAnnihilator_singleton_zero : rightAnnihilator ({0} : Set R) = ⊤ := by
  ext r; simp [mem_rightAnnihilator_iff]

/-- The two-sided annihilator of `{0}` is `⊤`. -/
@[simp] theorem biAnnihilator_singleton_zero : biAnnihilator ({0} : Set R) = ⊤ := by
  simp [biAnnihilator_def]

/-- The left annihilator of any subset $s \subseteq R$ is a left ideal subring of $R$. -/
theorem isLeftIdeal_leftAnnihilator (s : Set R) : (leftAnnihilator s).IsLeftIdeal :=
  fun u r hr x hx ↦ by rw [mul_assoc, hr x hx, mul_zero]

/-- If $s \subseteq R$ is stable under left multiplication by $R$, then its left annihilator is a
two-sided ideal subring of $R$. -/
theorem isTwoSidedIdeal_leftAnnihilator_of_mul_left {s : Set R}
    (hs : ∀ r : R, ∀ x ∈ s, r * x ∈ s) : (leftAnnihilator s).IsTwoSidedIdeal :=
  ⟨isLeftIdeal_leftAnnihilator s, fun {u _} hr x hx ↦ by rw [mul_assoc]; exact hr _ (hs u x hx)⟩

/-- The right annihilator of any subset $s \subseteq R$ is a right ideal subring of $R$. -/
theorem isRightIdeal_rightAnnihilator (s : Set R) : (rightAnnihilator s).IsRightIdeal :=
  fun u r hr x hx ↦ by rw [← mul_assoc, hr x hx, zero_mul]

/-- If $s \subseteq R$ is stable under right multiplication by $R$, then its right annihilator is a
two-sided ideal subring of $R$. -/
theorem isTwoSidedIdeal_rightAnnihilator_of_mul_right {s : Set R}
    (hs : ∀ r : R, ∀ x ∈ s, x * r ∈ s) : (rightAnnihilator s).IsTwoSidedIdeal :=
  ⟨fun {u _} hr x hx ↦ by rw [← mul_assoc]; exact hr _ (hs u x hx), isRightIdeal_rightAnnihilator s⟩

/-- Left annihilator reverses subset inclusion. -/
theorem leftAnnihilator_anti {s t : Set R} (hst : s ⊆ t) :
    leftAnnihilator t ≤ leftAnnihilator s := fun _ hr x hx ↦ hr x (hst hx)

/-- Right annihilator reverses subset inclusion. -/
theorem rightAnnihilator_anti {s t : Set R} (hst : s ⊆ t) :
    rightAnnihilator t ≤ rightAnnihilator s := fun _ hr x hx ↦ hr x (hst hx)

/-- Mutual annihilation adjunction: $s \subseteq \mathrm{ann}_{\mathrm{L}}(t)$ if and only if
$t \subseteq \mathrm{ann}_{\mathrm{R}}(s)$. -/
theorem subset_leftAnnihilator_iff_subset_rightAnnihilator {s t : Set R} :
    s ⊆ (leftAnnihilator t : Set R) ↔ t ⊆ (rightAnnihilator s : Set R) :=
  ⟨fun h _ hy _ hx ↦ h hx _ hy, fun h _ hx _ hy ↦ h hy _ hx⟩

/-- Antitone Galois connection between `rightAnnihilator` and `leftAnnihilator` viewed through
`OrderDual`. -/
theorem gc_leftAnnihilator_rightAnnihilator :
    GaloisConnection
      (fun s : Set R ↦ OrderDual.toDual (rightAnnihilator s : Set R))
      (fun t : (Set R)ᵒᵈ ↦ (leftAnnihilator (OrderDual.ofDual t) : Set R)) :=
  fun _ _ ↦ subset_leftAnnihilator_iff_subset_rightAnnihilator.symm

/-- Every subset $s \subseteq R$ is contained in the left annihilator of its right annihilator. -/
theorem subset_leftAnnihilator_rightAnnihilator (s : Set R) :
    s ⊆ (leftAnnihilator (rightAnnihilator s : Set R) : Set R) :=
  subset_leftAnnihilator_iff_subset_rightAnnihilator.mpr Set.Subset.rfl

/-- Every subset $s \subseteq R$ is contained in the right annihilator of its left annihilator. -/
theorem subset_rightAnnihilator_leftAnnihilator (s : Set R) :
    s ⊆ (rightAnnihilator (leftAnnihilator s : Set R) : Set R) :=
  subset_leftAnnihilator_iff_subset_rightAnnihilator.mp Set.Subset.rfl

/-- Triple-annihilator stabilization for left annihilators:
$\mathrm{ann}_{\mathrm{L}}(\mathrm{ann}_{\mathrm{R}}(\mathrm{ann}_{\mathrm{L}}(s)))
= \mathrm{ann}_{\mathrm{L}}(s)$. -/
@[simp] theorem leftAnnihilator_rightAnnihilator_leftAnnihilator (s : Set R) :
    leftAnnihilator (rightAnnihilator (leftAnnihilator s : Set R) : Set R) = leftAnnihilator s :=
  le_antisymm (leftAnnihilator_anti (subset_rightAnnihilator_leftAnnihilator s))
    (subset_leftAnnihilator_rightAnnihilator (leftAnnihilator s : Set R))

/-- Triple-annihilator stabilization for right annihilators:
$\mathrm{ann}_{\mathrm{R}}(\mathrm{ann}_{\mathrm{L}}(\mathrm{ann}_{\mathrm{R}}(s)))
= \mathrm{ann}_{\mathrm{R}}(s)$. -/
@[simp] theorem rightAnnihilator_leftAnnihilator_rightAnnihilator (s : Set R) :
    rightAnnihilator (leftAnnihilator (rightAnnihilator s : Set R) : Set R) = rightAnnihilator s :=
  le_antisymm (rightAnnihilator_anti (subset_leftAnnihilator_rightAnnihilator s))
    (subset_rightAnnihilator_leftAnnihilator (rightAnnihilator s : Set R))

/-- Left annihilator converts binary unions into meets. -/
theorem leftAnnihilator_union (s t : Set R) :
    leftAnnihilator (s ∪ t) = leftAnnihilator s ⊓ leftAnnihilator t :=
  ext fun _ ↦ ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩

/-- Right annihilator converts binary unions into meets. -/
theorem rightAnnihilator_union (s t : Set R) :
    rightAnnihilator (s ∪ t) = rightAnnihilator s ⊓ rightAnnihilator t :=
  ext fun _ ↦ ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩

/-- Left annihilator converts arbitrary indexed unions into indexed infima. -/
theorem leftAnnihilator_iUnion {ι : Sort*} (s : ι → Set R) :
    leftAnnihilator (⋃ i, s i) = ⨅ i, leftAnnihilator (s i) := by
  ext r; simp only [mem_leftAnnihilator_iff, Set.mem_iUnion, mem_iInf, forall_exists_index]
  exact ⟨fun h i x hx ↦ h x i hx, fun h x i hx ↦ h i x hx⟩

/-- Right annihilator converts arbitrary indexed unions into indexed infima. -/
theorem rightAnnihilator_iUnion {ι : Sort*} (s : ι → Set R) :
    rightAnnihilator (⋃ i, s i) = ⨅ i, rightAnnihilator (s i) := by
  ext r; simp only [mem_rightAnnihilator_iff, Set.mem_iUnion, mem_iInf, forall_exists_index]
  exact ⟨fun h i x hx ↦ h x i hx, fun h x i hx ↦ h i x hx⟩

/-- Passing from $s \subseteq R$ to the generated non-unital subring `closure s` leaves the left
annihilator unchanged. -/
@[simp] theorem leftAnnihilator_closure (s : Set R) :
    leftAnnihilator (closure s : Set R) = leftAnnihilator s := by
  refine le_antisymm (leftAnnihilator_anti subset_closure) fun r hr x hx ↦ ?_
  have hsle : closure s ≤ rightAnnihilator {r} := closure_le.mpr fun z hz y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact mem_leftAnnihilator_iff.mp hr z hz
  exact mem_rightAnnihilator_iff.mp (hsle hx) r (Set.mem_singleton r)

/-- Passing from $s \subseteq R$ to the generated non-unital subring `closure s` leaves the right
annihilator unchanged. -/
@[simp] theorem rightAnnihilator_closure (s : Set R) :
    rightAnnihilator (closure s : Set R) = rightAnnihilator s := by
  refine le_antisymm (rightAnnihilator_anti subset_closure) fun r hr x hx ↦ ?_
  have hsle : closure s ≤ leftAnnihilator {r} := closure_le.mpr fun z hz y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact mem_rightAnnihilator_iff.mp hr z hz
  exact mem_leftAnnihilator_iff.mp (hsle hx) r (Set.mem_singleton r)

/-- Passing from $s \subseteq R$ to `closure s` leaves the two-sided annihilator unchanged. -/
@[simp] theorem biAnnihilator_closure (s : Set R) :
    biAnnihilator (closure s : Set R) = biAnnihilator s := by simp [biAnnihilator_def]

/-- In a non-unital ring without zero divisors, every subset $s \subseteq R$ either lies inside
$\{0\}$ or has trivial left and right annihilators. -/
theorem subset_singleton_zero_or_leftAnnihilator_eq_bot [NoZeroDivisors R] (s : Set R) :
    s ⊆ {0} ∨ (leftAnnihilator s = ⊥ ∧ rightAnnihilator s = ⊥) := by
  by_cases hs : s ⊆ {0}
  · exact Or.inl hs
  · obtain ⟨x₀, hx₀s, hx₀⟩ : ∃ x₀ ∈ s, x₀ ≠ 0 := by
      by_contra! h; exact hs fun x hx ↦ Set.mem_singleton_iff.mpr (h x hx)
    exact Or.inr
      ⟨eq_bot_iff.mpr fun r hr ↦ mem_bot.mpr
        ((mul_eq_zero.mp (mem_leftAnnihilator_iff.mp hr x₀ hx₀s)).resolve_right hx₀),
       eq_bot_iff.mpr fun r hr ↦ mem_bot.mpr
        ((mul_eq_zero.mp (mem_rightAnnihilator_iff.mp hr x₀ hx₀s)).resolve_left hx₀)⟩
end Annihilators

/-! ### Multiplicative power filtration and nilpotent non-unital subrings -/

section PowerFiltration
variable {R : Type*} [NonUnitalRing R]

/-- The inductively defined set $P_n(A)$ of right-associated $(n+1)$-fold products of elements of
a non-unital subring $A \subseteq R$, with $P_0(A) = A$ and
$P_{n+1}(A) = \{x y \mid x \in A,\, y \in P_n(A)\}$. -/
def prodSet (A : NonUnitalSubring R) : ℕ → Set R
  | 0 => A
  | n + 1 => {z | ∃ x ∈ A, ∃ y ∈ prodSet A n, x * y = z}

/-- The zero-th product set `A.prodSet 0` is the carrier `(A : Set R)`. -/
@[simp] theorem prodSet_zero (A : NonUnitalSubring R) : A.prodSet 0 = (A : Set R) := rfl

/-- The `(n + 1)`-st product set consists of products `x * y` with `x ∈ A` and `y ∈ A.prodSet n`. -/
@[simp] theorem prodSet_succ (A : NonUnitalSubring R) (n : ℕ) :
    A.prodSet (n + 1) = {z | ∃ x ∈ A, ∃ y ∈ A.prodSet n, x * y = z} := rfl

/-- Right-associated product $f(0) \cdot (f(1) \cdots f(n))$ of a non-empty $(n+1)$-tuple in a
multiplicative magma. -/
def tupleProd {M : Type*} [Mul M] : {n : ℕ} → (Fin (n + 1) → M) → M
  | 0, f => f 0
  | n + 1, f => f 0 * tupleProd (fun i : Fin (n + 1) ↦ f i.succ)

/-- The `tupleProd` of a singleton tuple `f : Fin 1 → M` is `f 0`. -/
@[simp] theorem tupleProd_zero {M : Type*} [Mul M] (f : Fin 1 → M) : tupleProd f = f 0 := rfl

/-- Recursive unfolding of `tupleProd` on a `(n + 2)`-tuple as `f 0 * tupleProd (f ∘ Fin.succ)`. -/
@[simp] theorem tupleProd_succ {M : Type*} [Mul M] {n : ℕ} (f : Fin (n + 2) → M) :
    tupleProd f = f 0 * tupleProd (fun i : Fin (n + 1) ↦ f i.succ) := rfl

/-- Coercing `tupleProd f` into `WithOne M` agrees with
`(List.ofFn fun i ↦ (f i : WithOne M)).prod`. -/
@[simp] theorem coe_tupleProd_withOne {M : Type*} [Mul M] {n : ℕ} (f : Fin (n + 1) → M) :
    ((tupleProd f : M) : WithOne M) = (List.ofFn fun i ↦ (f i : WithOne M)).prod := by
  induction n with
  | zero => simp [tupleProd, List.ofFn_succ]
  | succ n ih =>
    rw [tupleProd_succ, WithOne.coe_mul, ih, List.ofFn_succ (f := fun i ↦ (f i : WithOne M)),
      List.prod_cons]

/-- In a monoid $M$, `tupleProd f` agrees with `(List.ofFn f).prod`. -/
theorem tupleProd_eq_ofFn_prod {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    tupleProd f = (List.ofFn f).prod := by
  induction n with
  | zero => simp [tupleProd, List.ofFn_succ]
  | succ n ih => rw [tupleProd_succ, ih, List.ofFn_succ (f := f), List.prod_cons]

/-- Successive product sets decrease: $P_{n+1}(A) \subseteq P_n(A)$. -/
theorem prodSet_succ_subset (A : NonUnitalSubring R) :
    ∀ n : ℕ, A.prodSet (n + 1) ⊆ A.prodSet n
  | 0 => fun _ ⟨_, hx, _, hy, hxy⟩ ↦ hxy ▸ A.mul_mem hx hy
  | n + 1 => fun _ ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, prodSet_succ_subset A n hy, hxy⟩

/-- The product-set sequence $P_n(A)$ is antitone in $n \in \mathbb{N}$. -/
theorem prodSet_antitone (A : NonUnitalSubring R) : Antitone A.prodSet :=
  antitone_nat_of_succ_le (prodSet_succ_subset A)

/-- Graded multiplicativity on generator product sets:
$P_m(A) \cdot P_n(A) \subseteq P_{m+n+1}(A)$. -/
theorem mul_mem_prodSet_add (A : NonUnitalSubring R) :
    ∀ {m n : ℕ} {x y : R}, x ∈ A.prodSet m → y ∈ A.prodSet n → x * y ∈ A.prodSet (m + n + 1)
  | 0, n, x, y, hx, hy => by rw [zero_add]; exact ⟨x, hx, y, hy, rfl⟩
  | m + 1, n, _, y, ⟨a, ha, u, hu, rfl⟩, hy => by
    rw [mul_assoc, Nat.succ_add]; exact ⟨a, ha, u * y, mul_mem_prodSet_add A hu hy, rfl⟩

private lemma mul_mem_closure_prodSet_add (A : NonUnitalSubring R) {m n : ℕ} {x y : R}
    (hx : x ∈ AddSubgroup.closure (A.prodSet m)) (hy : y ∈ AddSubgroup.closure (A.prodSet n)) :
    x * y ∈ AddSubgroup.closure (A.prodSet (m + n + 1)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem u hu =>
    induction hy using AddSubgroup.closure_induction with
    | mem v hv => exact AddSubgroup.subset_closure (mul_mem_prodSet_add A hu hv)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa only [mul_add] using add_mem h₁ h₂
    | neg _ _ h => simpa only [mul_neg] using neg_mem h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa only [add_mul] using add_mem h₁ h₂
  | neg _ _ h => simpa only [neg_mul] using neg_mem h

/-- The $(n+1)$-st multiplicative power $A^{\langle n+1 \rangle}$ of a non-unital subring
$A \subseteq R$, defined as the additive subgroup generated by $P_n(A)$ equipped with its
inherited multiplication. -/
def powSucc (A : NonUnitalSubring R) (n : ℕ) : NonUnitalSubring R :=
  NonUnitalSubring.mk' (AddSubgroup.closure (A.prodSet n) : Set R)
    { carrier := (AddSubgroup.closure (A.prodSet n) : Set R)
      mul_mem' := fun {x y} hx hy ↦ by
        exact AddSubgroup.closure_mono (prodSet_antitone A (by omega : n ≤ n + n + 1))
          (mul_mem_closure_prodSet_add A hx hy) } (AddSubgroup.closure (A.prodSet n)) rfl rfl

/-- The carrier set of `A.powSucc n` is `(AddSubgroup.closure (A.prodSet n) : Set R)`. -/
theorem powSucc_def (A : NonUnitalSubring R) (n : ℕ) :
    (A.powSucc n : Set R) = (AddSubgroup.closure (A.prodSet n) : Set R) := rfl

/-- The underlying additive subgroup of `A.powSucc n` is `AddSubgroup.closure (A.prodSet n)`. -/
@[simp] theorem toAddSubgroup_powSucc (A : NonUnitalSubring R) (n : ℕ) :
    (A.powSucc n).toAddSubgroup = AddSubgroup.closure (A.prodSet n) := rfl

/-- An element `x : R` belongs to `A.powSucc n` if and only if
`x ∈ AddSubgroup.closure (A.prodSet n)`. -/
@[simp, grind =] theorem mem_powSucc_iff {A : NonUnitalSubring R} {n : ℕ} {x : R} :
    x ∈ A.powSucc n ↔ x ∈ AddSubgroup.closure (A.prodSet n) := Iff.rfl

/-- Every generator in $P_n(A)$ lies in $A^{\langle n+1 \rangle}$. -/
theorem prodSet_subset_powSucc (A : NonUnitalSubring R) (n : ℕ) :
    A.prodSet n ⊆ (A.powSucc n : Set R) := AddSubgroup.subset_closure

/-- The initial multiplicative power $A^{\langle 1 \rangle}$ (`powSucc 0`) equals $A$. -/
@[simp] theorem powSucc_zero (A : NonUnitalSubring R) : A.powSucc 0 = A :=
  toAddSubgroup_injective (AddSubgroup.closure_eq A.toAddSubgroup)

/-- Successive multiplicative powers decrease:
$A^{\langle n+2 \rangle} \le A^{\langle n+1 \rangle}$. -/
theorem powSucc_succ_le (A : NonUnitalSubring R) (n : ℕ) : A.powSucc (n + 1) ≤ A.powSucc n :=
  AddSubgroup.closure_mono (prodSet_succ_subset A n)

/-- The shift-indexed power filtration `powSucc` is antitone in the index $n \in \mathbb{N}$. -/
theorem powSucc_antitone (A : NonUnitalSubring R) : Antitone A.powSucc :=
  antitone_nat_of_succ_le A.powSucc_succ_le

/-- Every multiplicative power $A^{\langle n+1 \rangle}$ is contained in $A$. -/
theorem powSucc_le_self (A : NonUnitalSubring R) (n : ℕ) : A.powSucc n ≤ A :=
  (A.powSucc_antitone (Nat.zero_le n)).trans_eq A.powSucc_zero

/-- Graded multiplicativity of the shift-indexed power filtration: if
$x \in A^{\langle m+1 \rangle}$ and $y \in A^{\langle n+1 \rangle}$, then
$x y \in A^{\langle m+n+2 \rangle}$. -/
theorem mul_mem_powSucc_add {A : NonUnitalSubring R} {m n : ℕ} {x y : R} (hx : x ∈ A.powSucc m)
    (hy : y ∈ A.powSucc n) : x * y ∈ A.powSucc (m + n + 1) := mul_mem_closure_prodSet_add A hx hy

/-- Left ideal absorption of $A^{\langle n+1 \rangle}$ by elements of $A$: if $a \in A$ and
$y \in A^{\langle n+1 \rangle}$, then $a y \in A^{\langle n+1 \rangle}$. -/
theorem mul_left_mem_powSucc_of_mem {A : NonUnitalSubring R} {n : ℕ} {a y : R} (ha : a ∈ A)
    (hy : y ∈ A.powSucc n) : a * y ∈ A.powSucc n := by
  have hay : a * y ∈ A.powSucc (0 + n + 1) :=
    mul_mem_powSucc_add (A.prodSet_subset_powSucc 0 ha) hy
  rw [zero_add] at hay; exact A.powSucc_succ_le n hay

/-- Right ideal absorption of $A^{\langle n+1 \rangle}$ by elements of $A$: if
$x \in A^{\langle n+1 \rangle}$ and $a \in A$, then $x a \in A^{\langle n+1 \rangle}$. -/
theorem mul_right_mem_powSucc_of_mem {A : NonUnitalSubring R} {n : ℕ} {x a : R}
    (hx : x ∈ A.powSucc n) (ha : a ∈ A) : x * a ∈ A.powSucc n :=
  A.powSucc_succ_le n
    (mul_mem_powSucc_add (A := A) (m := n) (n := 0) hx (A.prodSet_subset_powSucc 0 ha))

/-- Viewed inside the non-unital ring $A$, every power $A^{\langle n+1 \rangle}$ is a two-sided
ideal subring of $A$. -/
theorem isTwoSidedIdeal_powSucc_comap_subtype (A : NonUnitalSubring R) (n : ℕ) :
    ((A.powSucc n).comap (NonUnitalSubringClass.subtype A)).IsTwoSidedIdeal :=
  ⟨fun {a _} hx ↦ mul_left_mem_powSucc_of_mem a.property hx,
    fun {a _} hx ↦ mul_right_mem_powSucc_of_mem hx a.property⟩

private lemma mul_left_mem_prodSet_of_isLeftIdeal {A : NonUnitalSubring R} (hA : A.IsLeftIdeal) :
    ∀ {n : ℕ} (r : R) {z : R}, z ∈ A.prodSet n → r * z ∈ A.prodSet n
  | 0, _, _, hz => hA hz
  | _ + 1, r, _, ⟨x, hx, y, hy, rfl⟩ => ⟨r * x, hA hx, y, hy, mul_assoc r x y⟩

private lemma mul_right_mem_prodSet_of_isRightIdeal {A : NonUnitalSubring R}
    (hA : A.IsRightIdeal) : ∀ {n : ℕ} (r : R) {z : R}, z ∈ A.prodSet n → z * r ∈ A.prodSet n
  | 0, _, _, hz => hA hz
  | _ + 1, r, _, ⟨x, hx, y, hy, rfl⟩ =>
    ⟨x, hx, y * r, mul_right_mem_prodSet_of_isRightIdeal hA r hy, (mul_assoc x y r).symm⟩

/-- Every multiplicative power $A^{\langle n+1 \rangle}$ of a left ideal subring $A \subseteq R$
is a left ideal subring of $R$. -/
theorem IsLeftIdeal.powSucc {A : NonUnitalSubring R} (hA : A.IsLeftIdeal) (n : ℕ) :
    (A.powSucc n).IsLeftIdeal := by
  intro r z hz; rw [mem_powSucc_iff] at hz ⊢
  induction hz using AddSubgroup.closure_induction with
  | mem u hu => exact AddSubgroup.subset_closure (mul_left_mem_prodSet_of_isLeftIdeal hA r hu)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa only [mul_add] using add_mem h₁ h₂
  | neg _ _ h => simpa only [mul_neg] using neg_mem h

/-- Every multiplicative power $A^{\langle n+1 \rangle}$ of a right ideal subring $A \subseteq R$
is a right ideal subring of $R$. -/
theorem IsRightIdeal.powSucc {A : NonUnitalSubring R} (hA : A.IsRightIdeal) (n : ℕ) :
    (A.powSucc n).IsRightIdeal := by
  intro r z hz; rw [mem_powSucc_iff] at hz ⊢
  induction hz using AddSubgroup.closure_induction with
  | mem u hu => exact AddSubgroup.subset_closure (mul_right_mem_prodSet_of_isRightIdeal hA r hu)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa only [add_mul] using add_mem h₁ h₂
  | neg _ _ h => simpa only [neg_mul] using neg_mem h

/-- Every multiplicative power $A^{\langle n+1 \rangle}$ of a two-sided ideal subring
$A \subseteq R$ is a two-sided ideal subring of $R$. -/
theorem IsTwoSidedIdeal.powSucc {A : NonUnitalSubring R} (hA : A.IsTwoSidedIdeal) (n : ℕ) :
    (A.powSucc n).IsTwoSidedIdeal := ⟨hA.1.powSucc n, hA.2.powSucc n⟩

/-- Membership in $P_n(A)$ is equivalent to being the product `tupleProd f` of an $(n+1)$-tuple
$f : \mathrm{Fin}(n+1) \to R$ of elements of $A$. -/
theorem mem_prodSet_iff_exists_tupleProd {A : NonUnitalSubring R} {n : ℕ} {z : R} :
    z ∈ A.prodSet n ↔ ∃ f : Fin (n + 1) → R, (∀ i, f i ∈ A) ∧ tupleProd f = z := by
  induction n generalizing z with
  | zero => exact ⟨fun hz ↦ ⟨fun _ ↦ z, fun _ ↦ hz, rfl⟩, fun ⟨f, hf, hfz⟩ ↦ hfz ▸ hf 0⟩
  | succ n ih =>
    refine ⟨?_, fun ⟨f, hf, hfz⟩ ↦ hfz ▸ ⟨f 0, hf 0, tupleProd (fun i ↦ f i.succ),
      ih.mpr ⟨fun i ↦ f i.succ, fun i ↦ hf i.succ, rfl⟩, rfl⟩⟩
    rintro ⟨x, hx, y, hy, rfl⟩; obtain ⟨g, hg, rfl⟩ := ih.mp hy
    exact ⟨Fin.cons x g, Fin.forall_fin_succ.mpr ⟨hx, hg⟩, by simp [tupleProd]⟩

/-- The $(n+1)$-st multiplicative power $A^{\langle n+1 \rangle}$ vanishes if and only if its
generator set $P_n(A)$ lies in $\{0\}$. -/
theorem powSucc_eq_bot_iff_prodSet {A : NonUnitalSubring R} {n : ℕ} :
    A.powSucc n = ⊥ ↔ A.prodSet n ⊆ {0} := by
  rw [← toAddSubgroup_injective.eq_iff, toAddSubgroup_powSucc]
  have hbot : (⊥ : NonUnitalSubring R).toAddSubgroup = ⊥ := by ext x; simp [mem_bot]
  rw [hbot, AddSubgroup.closure_eq_bot_iff]

/-- Over an arbitrary associative non-unital ring $R$, $A^{\langle n+1 \rangle} = \bot$ if and
only if every $(n+1)$-tuple of elements of $A$ has vanishing product `tupleProd f = 0`. -/
theorem powSucc_eq_bot_iff_tupleProd {A : NonUnitalSubring R} {n : ℕ} :
    A.powSucc n = ⊥ ↔ ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ A) → tupleProd f = 0 := by
  rw [powSucc_eq_bot_iff_prodSet]
  exact ⟨fun h f hf ↦ Set.mem_singleton_iff.mp (h (mem_prodSet_iff_exists_tupleProd.mpr
    ⟨f, hf, rfl⟩)), fun h _ hz ↦ by
      obtain ⟨f, hf, rfl⟩ := mem_prodSet_iff_exists_tupleProd.mp hz
      exact Set.mem_singleton_iff.mpr (h f hf)⟩

/-- Over an arbitrary associative non-unital ring $R$, $A^{\langle n+1 \rangle} = \bot$ if and
only if every $(n+1)$-tuple in $A$ has `(List.ofFn ...).prod` equal to `(0 : R)` in the monoid
`WithOne R`. -/
theorem powSucc_eq_bot_iff_withOne_ofFn_prod {A : NonUnitalSubring R} {n : ℕ} :
    A.powSucc n = ⊥ ↔
      ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ A) →
        (List.ofFn fun i ↦ (f i : WithOne R)).prod = ((0 : R) : WithOne R) := by
  rw [powSucc_eq_bot_iff_tupleProd]
  exact forall₂_congr fun f _ ↦ by rw [← coe_tupleProd_withOne, WithOne.coe_inj]

/-- A non-unital subring $A \subseteq R$ is nilpotent if $A^{\langle n+1 \rangle} = \bot$ for some
$n \in \mathbb{N}$. -/
def IsNilpotent (A : NonUnitalSubring R) : Prop := ∃ n : ℕ, A.powSucc n = ⊥

/-- A non-unital subring `A` is nilpotent if and only if `A.powSucc n = ⊥` for some `n : ℕ`. -/
@[grind =] theorem isNilpotent_iff {A : NonUnitalSubring R} :
    A.IsNilpotent ↔ ∃ n : ℕ, A.powSucc n = ⊥ := Iff.rfl

private lemma mem_prodSet_of_isIdempotentElem {A : NonUnitalSubring R} {e : R} (heA : e ∈ A)
    (he : IsIdempotentElem e) : ∀ n : ℕ, e ∈ A.prodSet n
  | 0 => heA
  | n + 1 => ⟨e, heA, e, mem_prodSet_of_isIdempotentElem heA he n, he.eq⟩

/-- Every idempotent element $e \in A$ ($e^2 = e$) of a nilpotent non-unital subring $A \subseteq R$
is equal to $0$. -/
theorem IsNilpotent.eq_zero_of_isIdempotentElem {A : NonUnitalSubring R} (hA : A.IsNilpotent)
    {e : R} (heA : e ∈ A) (he : IsIdempotentElem e) : e = 0 := by
  obtain ⟨n, hn⟩ := hA
  exact Set.mem_singleton_iff.mp
    ((powSucc_eq_bot_iff_prodSet.mp hn) (mem_prodSet_of_isIdempotentElem heA he n))
end PowerFiltration

section UnitalPowerFiltration
variable {R : Type*} [Ring R]

/-- Over a unital ring $R$, $A^{\langle n+1 \rangle} = \bot$ if and only if `(List.ofFn f).prod = 0`
for every $(n+1)$-tuple $f : \mathrm{Fin}(n+1) \to R$ of elements of $A$. -/
theorem powSucc_eq_bot_iff_ofFn_prod {A : NonUnitalSubring R} {n : ℕ} :
    A.powSucc n = ⊥ ↔ ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ A) → (List.ofFn f).prod = 0 := by
  rw [powSucc_eq_bot_iff_tupleProd]; exact forall₂_congr fun f _ ↦ by rw [tupleProd_eq_ofFn_prod]

/-- In a nontrivial unital ring $R$, no nilpotent non-unital subring contains $1$. -/
theorem IsNilpotent.one_notMem [Nontrivial R] {A : NonUnitalSubring R} (hA : A.IsNilpotent) :
    (1 : R) ∉ A := fun h1 ↦ one_ne_zero (hA.eq_zero_of_isIdempotentElem h1 IsIdempotentElem.one)
end UnitalPowerFiltration

end NonUnitalSubring

/-! ### Concrete $2 \times 2$ integer matrix idealizer and non-tautology witnesses -/

namespace Matrix

/-- The non-unital subring $N \subseteq M_2(\mathbb{Z})$ of strictly upper-triangular $2 \times 2$
integer matrices $\bigl(\begin{smallmatrix} 0 & b \\ 0 & 0 \end{smallmatrix}\bigr)$. -/
def strictlyUpperTriangular2Int : NonUnitalSubring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {M N} hM hN :=
    ⟨by rw [Matrix.add_apply, hM.1, hN.1, add_zero],
      by rw [Matrix.add_apply, hM.2.1, hN.2.1, add_zero],
      by rw [Matrix.add_apply, hM.2.2, hN.2.2, add_zero]⟩
  neg_mem' {M} hM :=
    ⟨by rw [Matrix.neg_apply, hM.1, neg_zero], by rw [Matrix.neg_apply, hM.2.1, neg_zero],
      by rw [Matrix.neg_apply, hM.2.2, neg_zero]⟩
  mul_mem' {M N} hM hN :=
    ⟨by rw [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hN.2.1, zero_mul, mul_zero, add_zero],
      by rw [Matrix.mul_apply, Fin.sum_univ_two, hM.2.1, hM.2.2, zero_mul, zero_mul, add_zero],
      by rw [Matrix.mul_apply, Fin.sum_univ_two, hM.2.1, hM.2.2, zero_mul, zero_mul, add_zero]⟩

/-- The carrier set of `strictlyUpperTriangular2Int` consists of `2 × 2` integer matrices whose
`(0, 0)`, `(1, 0)`, and `(1, 1)` entries vanish. -/
@[simp, norm_cast] theorem coe_strictlyUpperTriangular2Int :
    (strictlyUpperTriangular2Int : Set (Matrix (Fin 2) (Fin 2) ℤ)) =
      {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0} := rfl

/-- A `2 × 2` integer matrix `M` belongs to `strictlyUpperTriangular2Int` if and only if
`M 0 0 = 0`, `M 1 0 = 0`, and `M 1 1 = 0`. -/
@[simp, grind =] theorem mem_strictlyUpperTriangular2Int_iff {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ strictlyUpperTriangular2Int ↔ M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := Iff.rfl

/-- The subring $B \subseteq M_2(\mathbb{Z})$ of upper-triangular $2 \times 2$ integer matrices
$\bigl(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\bigr)$, viewed as a
`NonUnitalSubring`. -/
def upperTriangular2Int : NonUnitalSubring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | M 1 0 = 0}
  zero_mem' := rfl
  add_mem' {M N} hM hN := by change (M + N) 1 0 = 0; rw [Matrix.add_apply, hM, hN, add_zero]
  neg_mem' {M} hM := by change (-M) 1 0 = 0; rw [Matrix.neg_apply, hM, neg_zero]
  mul_mem' {M N} hM hN := by
    change (M * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM, hN, zero_mul, mul_zero, add_zero]

/-- The carrier set of `upperTriangular2Int` consists of `2 × 2` integer matrices with
`M 1 0 = 0`. -/
@[simp, norm_cast] theorem coe_upperTriangular2Int :
    (upperTriangular2Int : Set (Matrix (Fin 2) (Fin 2) ℤ)) = {M | M 1 0 = 0} := rfl

/-- A `2 × 2` integer matrix `M` belongs to `upperTriangular2Int` if and only if `M 1 0 = 0`. -/
@[simp, grind =] theorem mem_upperTriangular2Int_iff {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ upperTriangular2Int ↔ M 1 0 = 0 := Iff.rfl

private lemma single_zero_one_mem_strictlyUpperTriangular2Int :
    single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) ∈ strictlyUpperTriangular2Int := by
  rw [mem_strictlyUpperTriangular2Int_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma mul_eq_zero_of_mem_strictlyUpperTriangular2Int {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ strictlyUpperTriangular2Int) (hN : N ∈ strictlyUpperTriangular2Int) :
    M * N = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2.1, hM.2.2, hN.1, hN.2.1, hN.2.2]

/-- The second multiplicative power $N^{\langle 2 \rangle}$ of strictly upper-triangular
$2 \times 2$ integer matrices vanishes. -/
@[simp] theorem powSucc_one_strictlyUpperTriangular2Int :
    strictlyUpperTriangular2Int.powSucc 1 = ⊥ := by
  rw [NonUnitalSubring.powSucc_eq_bot_iff_prodSet]; rintro _ ⟨M, hM, N, hN, rfl⟩
  exact Set.mem_singleton_iff.mpr (mul_eq_zero_of_mem_strictlyUpperTriangular2Int hM hN)

/-- The non-unital subring of strictly upper-triangular $2 \times 2$ integer matrices is
nilpotent. -/
theorem isNilpotent_strictlyUpperTriangular2Int :
    strictlyUpperTriangular2Int.IsNilpotent := ⟨1, powSucc_one_strictlyUpperTriangular2Int⟩

/-- The Ore–Robson two-sided idealizer of strictly upper-triangular $2 \times 2$ integer matrices
is the subring of upper-triangular $2 \times 2$ integer matrices. -/
@[simp] theorem idealizer_strictlyUpperTriangular2Int :
    strictlyUpperTriangular2Int.idealizer = upperTriangular2Int := by
  ext M; rw [NonUnitalSubring.mem_idealizer_iff, mem_upperTriangular2Int_iff]
  refine ⟨fun hM ↦ ?_, fun hM X hX ↦ ?_⟩
  · have hME := (hM _ single_zero_one_mem_strictlyUpperTriangular2Int).1
    rw [mem_strictlyUpperTriangular2Int_iff] at hME
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hME.2.2
  · rw [mem_strictlyUpperTriangular2Int_iff] at hX ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hX.1, hX.2.1, hX.2.2]

/-- Strictly upper-triangular $2 \times 2$ integer matrices strictly contain the zero subring. -/
theorem bot_lt_strictlyUpperTriangular2Int : ⊥ < strictlyUpperTriangular2Int := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem := single_zero_one_mem_strictlyUpperTriangular2Int
  rw [← h, NonUnitalSubring.mem_bot] at hmem
  have h01 := congrFun (congrFun hmem 0) 1; simp at h01

/-- Strictly upper-triangular $2 \times 2$ integer matrices are strictly contained in their
two-sided idealizer. -/
theorem strictlyUpperTriangular2Int_lt_idealizer :
    strictlyUpperTriangular2Int < strictlyUpperTriangular2Int.idealizer := by
  refine lt_of_le_of_ne strictlyUpperTriangular2Int.le_idealizer fun h ↦ ?_
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ strictlyUpperTriangular2Int.idealizer :=
    strictlyUpperTriangular2Int.one_mem_idealizer
  rw [← h, mem_strictlyUpperTriangular2Int_iff] at h1; exact one_ne_zero h1.1

/-- The idealizer of strictly upper-triangular $2 \times 2$ integer matrices is strictly contained
in the full matrix ring $M_2(\mathbb{Z})$. -/
theorem idealizer_strictlyUpperTriangular2Int_lt_top :
    strictlyUpperTriangular2Int.idealizer < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hE : single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) ∈ (⊤ : NonUnitalSubring _) :=
    NonUnitalSubring.mem_top _
  rw [← h, idealizer_strictlyUpperTriangular2Int, mem_upperTriangular2Int_iff] at hE; simp at hE

/-- Strictly upper-triangular $2 \times 2$ integer matrices do not form a left ideal subring of
$M_2(\mathbb{Z})$, since $E_{1,0} E_{0,1} = E_{1,1} \notin N$. -/
theorem not_isLeftIdeal_strictlyUpperTriangular2Int :
    ¬ strictlyUpperTriangular2Int.IsLeftIdeal := by
  intro h
  have hmem := h (r := single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))
    single_zero_one_mem_strictlyUpperTriangular2Int
  rw [single_mul_single_same, mul_one, mem_strictlyUpperTriangular2Int_iff] at hmem
  exact Int.one_ne_zero (by simpa using hmem.2.2)

/-- Strictly upper-triangular $2 \times 2$ integer matrices do not form a right ideal subring of
$M_2(\mathbb{Z})$, since $E_{0,1} E_{1,0} = E_{0,0} \notin N$. -/
theorem not_isRightIdeal_strictlyUpperTriangular2Int :
    ¬ strictlyUpperTriangular2Int.IsRightIdeal := by
  intro h
  have hmem := h (r := single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))
    single_zero_one_mem_strictlyUpperTriangular2Int
  rw [single_mul_single_same, mul_one, mem_strictlyUpperTriangular2Int_iff] at hmem
  exact Int.one_ne_zero (by simpa using hmem.1)

/-- Strictly upper-triangular $2 \times 2$ integer matrices do not form a two-sided ideal subring
of $M_2(\mathbb{Z})$. -/
theorem not_isTwoSidedIdeal_strictlyUpperTriangular2Int :
    ¬ strictlyUpperTriangular2Int.IsTwoSidedIdeal :=
  fun h ↦ not_isLeftIdeal_strictlyUpperTriangular2Int h.1

/-- Upper-triangular $2 \times 2$ integer matrices are not nilpotent as a non-unital subring of
$M_2(\mathbb{Z})$, since they contain the identity matrix $1$. -/
theorem not_isNilpotent_upperTriangular2Int : ¬ upperTriangular2Int.IsNilpotent :=
  fun h ↦ h.one_notMem (by rw [mem_upperTriangular2Int_iff]; simp)

end Matrix
