module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Ring-Alternative Loops, Chein–Goodaire's Criterion, and Separating Witnesses

A loop `L` is a *ring-alternative loop* (*RA loop*) if its loop algebra `MonoidAlgebra R L` over
every commutative ring `R` is an alternative ring (`IsAlternative (MonoidAlgebra R L)`). By
Chein–Goodaire's intrinsic loop-theoretic characterization, `L` is an RA loop if and only if the
integral loop ring `MonoidAlgebra ℤ L` is alternative, if and only if for every triple `u, v, w` in
`L`:
- **(a)** if `(u * v) * w = u * (v * w)`, then all six permutations of `u, v, w` associate; and
- **(b)** if `(u * v) * w ≠ u * (v * w)`, then `(u * v) * w = u * (w * v) = v * (u * w)`.

Every RA loop is a Moufang loop, every associative group is an RA loop, RA loops are preserved
under multiplicative isomorphisms and direct products with abelian groups, and the `16`-element
Cayley–Dickson octonion unit loop `Loop.OctonionUnitLoop` is a finite nonassociative RA loop.
Conversely, Chein's Moufang double `Loop.CheinMoufangDouble G` on `G × Bool` yields a Moufang loop
for every group `G`, and taking `G = Equiv.Perm (Fin 3)` produces a `12`-element Moufang loop that
is not an RA loop.

## Main declarations
- `Loop.IsRALoop`, `Loop.isRALoop_def`, `Loop.isRALoop_iff`, `Loop.Associates`,
  `Loop.associates_def`, `Loop.associates_iff`: ring-alternative loops and the associativity
  predicate on triples.
- `Loop.IsRALoop.isAlternative_monoidAlgebra`, `Loop.isRALoop_iff_int`,
  `Loop.IsRALoop.isMoufang`, `Loop.IsRALoop.associates_perm`,
  `Loop.IsRALoop.mul_eq_of_not_associates`, `Loop.isRALoop_iff_cheinGoodaire`,
  `Loop.isRALoop_iff_cheinGoodaire_of_not_mul_assoc`, `Loop.MulEquiv.isRALoop_iff`,
  `Loop.Group.isRALoop`, `Loop.IsRALoop.prod_commGroup`: Chein–Goodaire's characterization,
  invariance, and closure properties of RA loops.
- `Loop.OctonionUnitLoop.isRALoop`: the `16`-element Cayley–Dickson octonion unit loop is a
  nonassociative RA loop.
- `Loop.CheinMoufangDouble`, `Loop.CheinMoufangDouble.instLoop`,
  `Loop.CheinMoufangDouble.isMoufang`, `Loop.CheinMoufangDouble.not_mul_assoc_perm_fin3`,
  `Loop.CheinMoufangDouble.not_isRALoop_perm_fin3`,
  `Loop.exists_fintype_isMoufang_and_not_isRALoop`: Chein's Moufang double `M(G, 2)` and the
  `12`-element Moufang non-RA loop `M(S₃, 2)`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Loop

/-! ### Ring-Alternative Loops and Associating Triples -/

/-- A loop `L` is a *ring-alternative loop* (*RA loop*) if its loop algebra `MonoidAlgebra R L`
over every `Type`-level commutative ring `R` is an alternative ring. By
`Loop.IsRALoop.isAlternative_monoidAlgebra`, this implies alternativity of `MonoidAlgebra R L` for
commutative rings `R` in any universe. -/
def IsRALoop (L : Type u) [Loop L] : Prop :=
  ∀ (R : Type) [CommRing R], IsAlternative (MonoidAlgebra R L)

/-- Unfolded definition of `Loop.IsRALoop`. -/
theorem isRALoop_def (L : Type u) [Loop L] :
    IsRALoop L ↔ ∀ (R : Type) [CommRing R], IsAlternative (MonoidAlgebra R L) :=
  Iff.rfl

/-- Simp characterization of `Loop.IsRALoop`. -/
@[simp, grind =]
theorem isRALoop_iff (L : Type u) [Loop L] :
    IsRALoop L ↔ ∀ (R : Type) [CommRing R], IsAlternative (MonoidAlgebra R L) :=
  Iff.rfl

/-- Three elements `u, v, w` of a magma `M` *associate* if `(u * v) * w = u * (v * w)`. -/
def Associates {M : Type*} [Mul M] (u v w : M) : Prop :=
  (u * v) * w = u * (v * w)

/-- Unfolded definition of `Loop.Associates`. -/
theorem associates_def {M : Type*} [Mul M] (u v w : M) :
    Associates u v w ↔ (u * v) * w = u * (v * w) :=
  Iff.rfl

/-- Simp characterization of `Loop.Associates`. -/
@[simp, grind =]
theorem associates_iff {M : Type*} [Mul M] (u v w : M) :
    Associates u v w ↔ (u * v) * w = u * (v * w) :=
  Iff.rfl

/-! ### Chein–Goodaire Characterization of Ring-Alternative Loops -/

section CheinGoodaire

private theorem single_add_single_one_int_iff {M : Type*} (a b c d : M) :
    MonoidAlgebra.single a (1 : ℤ) + MonoidAlgebra.single b 1 =
      MonoidAlgebra.single c 1 + MonoidAlgebra.single d 1 ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : (1 : ℤ) ≠ 0 := one_ne_zero
  have h2 : (1 : ℤ) + 1 ≠ 0 := by decide
  rw [MonoidAlgebra.single_add_single_inj h1 h1]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨_, h⟩ | ⟨hc, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hc h2
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

section Necessity

variable {L : Type u} [Loop L]

private theorem isMoufang_of_isAlternative_int (hInt : IsAlternative (MonoidAlgebra ℤ L)) :
    IsMoufang L := by
  rw [isMoufang_iff]
  intro x y z
  have hm := moufang_left (A := MonoidAlgebra ℤ L)
    (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1) (MonoidAlgebra.single z 1)
  simp only [MonoidAlgebra.single_mul_single, one_mul] at hm
  exact ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp hm).symm

private theorem single_swap_left_int (hInt : IsAlternative (MonoidAlgebra ℤ L)) (u v w : L) :
    MonoidAlgebra.single ((u * v) * w) (1 : ℤ) + MonoidAlgebra.single ((v * u) * w) 1 =
      MonoidAlgebra.single (u * (v * w)) 1 + MonoidAlgebra.single (v * (u * w)) 1 := by
  have h := associator_add_swap_left (A := MonoidAlgebra ℤ L)
    (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1)
  simp only [associator_apply, MonoidAlgebra.single_mul_single, one_mul] at h
  calc
    MonoidAlgebra.single ((u * v) * w) (1 : ℤ) + MonoidAlgebra.single ((v * u) * w) 1
      = (MonoidAlgebra.single ((u * v) * w) (1 : ℤ) - MonoidAlgebra.single (u * (v * w)) 1 +
          (MonoidAlgebra.single ((v * u) * w) 1 - MonoidAlgebra.single (v * (u * w)) 1)) +
        (MonoidAlgebra.single (u * (v * w)) 1 + MonoidAlgebra.single (v * (u * w)) 1) := by
          abel
    _ = MonoidAlgebra.single (u * (v * w)) 1 + MonoidAlgebra.single (v * (u * w)) 1 := by
          rw [h, zero_add]

private theorem single_swap_right_int (hInt : IsAlternative (MonoidAlgebra ℤ L)) (u v w : L) :
    MonoidAlgebra.single ((u * v) * w) (1 : ℤ) + MonoidAlgebra.single ((u * w) * v) 1 =
      MonoidAlgebra.single (u * (v * w)) 1 + MonoidAlgebra.single (u * (w * v)) 1 := by
  have h := associator_add_swap_right (A := MonoidAlgebra ℤ L)
    (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1)
  simp only [associator_apply, MonoidAlgebra.single_mul_single, one_mul] at h
  calc
    MonoidAlgebra.single ((u * v) * w) (1 : ℤ) + MonoidAlgebra.single ((u * w) * v) 1
      = (MonoidAlgebra.single ((u * v) * w) (1 : ℤ) - MonoidAlgebra.single (u * (v * w)) 1 +
          (MonoidAlgebra.single ((u * w) * v) 1 - MonoidAlgebra.single (u * (w * v)) 1)) +
        (MonoidAlgebra.single (u * (v * w)) 1 + MonoidAlgebra.single (u * (w * v)) 1) := by
          abel
    _ = MonoidAlgebra.single (u * (v * w)) 1 + MonoidAlgebra.single (u * (w * v)) 1 := by
          rw [h, zero_add]

private theorem associates_swap_left_of_int (hInt : IsAlternative (MonoidAlgebra ℤ L))
    {u v w : L} (h : Associates u v w) : Associates v u w := by
  have hswap := (single_add_single_one_int_iff _ _ _ _).mp (single_swap_left_int hInt u v w)
  rcases hswap with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · rw [associates_iff] at h ⊢
    exact h2.trans (h.symm.trans h1)

private theorem associates_swap_right_of_int (hInt : IsAlternative (MonoidAlgebra ℤ L))
    {u v w : L} (h : Associates u v w) : Associates u w v := by
  have hswap := (single_add_single_one_int_iff _ _ _ _).mp (single_swap_right_int hInt u v w)
  rcases hswap with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · rw [associates_iff] at h ⊢
    exact h2.trans (h.symm.trans h1)

private theorem associates_perm_of_int (hInt : IsAlternative (MonoidAlgebra ℤ L))
    {u v w : L} (h : Associates u v w) :
    Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
      Associates w u v ∧ Associates w v u := by
  have huwv : Associates u w v := associates_swap_right_of_int hInt h
  have hvuw : Associates v u w := associates_swap_left_of_int hInt h
  have hvwu : Associates v w u := associates_swap_right_of_int hInt hvuw
  have hwuv : Associates w u v := associates_swap_left_of_int hInt huwv
  have hwvu : Associates w v u := associates_swap_left_of_int hInt hvwu
  exact ⟨huwv, hvuw, hvwu, hwuv, hwvu⟩

private theorem mul_eq_of_not_associates_of_int (hInt : IsAlternative (MonoidAlgebra ℤ L))
    {u v w : L} (h : ¬ Associates u v w) :
    (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w) := by
  have hswapR := (single_add_single_one_int_iff _ _ _ _).mp (single_swap_right_int hInt u v w)
  have hswapL := (single_add_single_one_int_iff _ _ _ _).mp (single_swap_left_int hInt u v w)
  refine ⟨?_, ?_⟩
  · rcases hswapR with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 h
    · exact h1
  · rcases hswapL with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 h
    · exact h1

end Necessity

section Sufficiency

variable {L : Type u} [Loop L]

private theorem associates_self_left_of_condB
    (hB : ∀ u v w : L, ¬ Associates u v w → (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w))
    (u w : L) : Associates u u w := by
  by_contra h
  exact h (hB u u w h).2

private theorem associates_self_right_of_condB
    (hB : ∀ u v w : L, ¬ Associates u v w → (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w))
    (u w : L) : Associates u w w := by
  by_contra h
  exact h (hB u w w h).1

private theorem single_swap_left_of_condAB
    (hA : ∀ u v w : L, Associates u v w →
      Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
        Associates w u v ∧ Associates w v u)
    (hB : ∀ u v w : L, ¬ Associates u v w → (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w))
    {R : Type v} [Semiring R] (u v w : L) (r : R) :
    MonoidAlgebra.single ((u * v) * w) r + MonoidAlgebra.single ((v * u) * w) r =
      MonoidAlgebra.single (u * (v * w)) r + MonoidAlgebra.single (v * (u * w)) r := by
  by_cases huvw : Associates u v w
  · have hvuw : Associates v u w := (hA u v w huvw).2.1
    rw [associates_iff] at huvw hvuw
    rw [huvw, hvuw]
  · have hvuw : ¬ Associates v u w := fun h ↦ huvw (hA v u w h).2.1
    have h1 := (hB u v w huvw).2
    have h2 := (hB v u w hvuw).2
    rw [h1, h2, add_comm]

private theorem single_swap_right_of_condAB
    (hA : ∀ u v w : L, Associates u v w →
      Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
        Associates w u v ∧ Associates w v u)
    (hB : ∀ u v w : L, ¬ Associates u v w → (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w))
    {R : Type v} [Semiring R] (u v w : L) (r : R) :
    MonoidAlgebra.single ((u * v) * w) r + MonoidAlgebra.single ((u * w) * v) r =
      MonoidAlgebra.single (u * (v * w)) r + MonoidAlgebra.single (u * (w * v)) r := by
  by_cases huvw : Associates u v w
  · have huwv : Associates u w v := (hA u v w huvw).1
    rw [associates_iff] at huvw huwv
    rw [huvw, huwv]
  · have huwv : ¬ Associates u w v := fun h ↦ huvw (hA u w v h).1
    have h1 := (hB u v w huvw).1
    have h2 := (hB u w v huwv).1
    rw [h1, h2, add_comm]

private theorem isAlternative_monoidAlgebra_of_condAB
    (hA : ∀ u v w : L, Associates u v w →
      Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
        Associates w u v ∧ Associates w v u)
    (hB : ∀ u v w : L, ¬ Associates u v w → (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w))
    (R : Type v) [CommRing R] : IsAlternative (MonoidAlgebra R L) := by
  have hlin_left : ∀ x₁ x₂ y : MonoidAlgebra R L,
      (x₁ * x₂ + x₂ * x₁) * y = x₁ * (x₂ * y) + x₂ * (x₁ * y) := by
    intro x₁ x₂ y
    induction x₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      calc
        ((a + b) * x₂ + x₂ * (a + b)) * y
          = ((a * x₂ + x₂ * a) + (b * x₂ + x₂ * b)) * y := by
              simp only [add_mul, mul_add]; abel_nf
        _ = (a * x₂ + x₂ * a) * y + (b * x₂ + x₂ * b) * y := add_mul _ _ _
        _ = (a * (x₂ * y) + x₂ * (a * y)) + (b * (x₂ * y) + x₂ * (b * y)) := by rw [ha, hb]
        _ = (a + b) * (x₂ * y) + x₂ * ((a + b) * y) := by
              simp only [add_mul, mul_add]; abel
    | single u r₁ =>
      induction x₂ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        calc
          (MonoidAlgebra.single u r₁ * (a + b) + (a + b) * MonoidAlgebra.single u r₁) * y
            = ((MonoidAlgebra.single u r₁ * a + a * MonoidAlgebra.single u r₁) +
                (MonoidAlgebra.single u r₁ * b + b * MonoidAlgebra.single u r₁)) * y := by
                simp only [add_mul, mul_add]; abel_nf
          _ = (MonoidAlgebra.single u r₁ * a + a * MonoidAlgebra.single u r₁) * y +
                (MonoidAlgebra.single u r₁ * b + b * MonoidAlgebra.single u r₁) * y := add_mul _ _ _
          _ = (MonoidAlgebra.single u r₁ * (a * y) + a * (MonoidAlgebra.single u r₁ * y)) +
                (MonoidAlgebra.single u r₁ * (b * y) + b * (MonoidAlgebra.single u r₁ * y)) := by
                rw [ha, hb]
          _ = MonoidAlgebra.single u r₁ * ((a + b) * y) +
                (a + b) * (MonoidAlgebra.single u r₁ * y) := by
                simp only [add_mul, mul_add]; abel
      | single v r₂ =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [mul_add, ha, hb]
          abel
        | single w r₃ =>
          simp only [MonoidAlgebra.single_mul_single, add_mul]
          have hc1 : r₂ * r₁ = r₁ * r₂ := mul_comm r₂ r₁
          have hc2 : r₁ * r₂ * r₃ = r₁ * (r₂ * r₃) := mul_assoc r₁ r₂ r₃
          have hc3 : r₂ * (r₁ * r₃) = r₁ * (r₂ * r₃) := mul_left_comm r₂ r₁ r₃
          rw [hc1, hc2, hc3]
          exact single_swap_left_of_condAB hA hB u v w (r₁ * (r₂ * r₃))
  have hlin_right : ∀ x y₁ y₂ : MonoidAlgebra R L,
      x * (y₁ * y₂ + y₂ * y₁) = (x * y₁) * y₂ + (x * y₂) * y₁ := by
    intro x y₁ y₂
    induction y₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      calc
        x * ((a + b) * y₂ + y₂ * (a + b))
          = x * ((a * y₂ + y₂ * a) + (b * y₂ + y₂ * b)) := by
              simp only [add_mul, mul_add]; abel_nf
        _ = x * (a * y₂ + y₂ * a) + x * (b * y₂ + y₂ * b) := mul_add _ _ _
        _ = ((x * a) * y₂ + (x * y₂) * a) + ((x * b) * y₂ + (x * y₂) * b) := by rw [ha, hb]
        _ = (x * (a + b)) * y₂ + (x * y₂) * (a + b) := by
              simp only [add_mul, mul_add]; abel
    | single v r₂ =>
      induction y₂ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        calc
          x * (MonoidAlgebra.single v r₂ * (a + b) + (a + b) * MonoidAlgebra.single v r₂)
            = x * ((MonoidAlgebra.single v r₂ * a + a * MonoidAlgebra.single v r₂) +
                (MonoidAlgebra.single v r₂ * b + b * MonoidAlgebra.single v r₂)) := by
                simp only [add_mul, mul_add]; abel_nf
          _ = x * (MonoidAlgebra.single v r₂ * a + a * MonoidAlgebra.single v r₂) +
                x * (MonoidAlgebra.single v r₂ * b + b * MonoidAlgebra.single v r₂) := mul_add _ _ _
          _ = ((x * MonoidAlgebra.single v r₂) * a + (x * a) * MonoidAlgebra.single v r₂) +
                ((x * MonoidAlgebra.single v r₂) * b + (x * b) * MonoidAlgebra.single v r₂) := by
                rw [ha, hb]
          _ = (x * MonoidAlgebra.single v r₂) * (a + b) +
                (x * (a + b)) * MonoidAlgebra.single v r₂ := by
                simp only [add_mul, mul_add]; abel
      | single w r₃ =>
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [add_mul, ha, hb]
          abel
        | single u r₁ =>
          simp only [MonoidAlgebra.single_mul_single, mul_add]
          have hc1 : r₃ * r₂ = r₂ * r₃ := mul_comm r₃ r₂
          have hc2 : r₁ * (r₂ * r₃) = r₁ * r₂ * r₃ := (mul_assoc r₁ r₂ r₃).symm
          have hc3 : r₁ * r₃ * r₂ = r₁ * r₂ * r₃ := mul_right_comm r₁ r₃ r₂
          rw [hc1, hc2, hc3]
          exact (single_swap_right_of_condAB hA hB u v w (r₁ * r₂ * r₃)).symm
  refine { left_alt := ?_, right_alt := ?_ }
  · intro x y
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      calc
        (a + b) * (a + b) * y
          = a * a * y + b * b * y + (a * b + b * a) * y := by
              simp only [add_mul, mul_add]; abel
        _ = a * (a * y) + b * (b * y) + (a * (b * y) + b * (a * y)) := by
              rw [ha, hb, hlin_left]
        _ = (a + b) * ((a + b) * y) := by
              simp only [add_mul, mul_add]; abel
    | single u r₁ =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [mul_add, ha, hb]
      | single w r₂ =>
        simp only [MonoidAlgebra.single_mul_single, mul_assoc]
        rw [(associates_self_left_of_condB hB u w : (u * u) * w = u * (u * w))]
  · intro x y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      calc
        x * (a + b) * (a + b)
          = x * a * a + x * b * b + (x * a * b + x * b * a) := by
              simp only [add_mul, mul_add]; abel
        _ = x * (a * a) + x * (b * b) + x * (a * b + b * a) := by
              rw [ha, hb, hlin_right]
        _ = x * ((a + b) * (a + b)) := by
              simp only [add_mul, mul_add]; abel
    | single w r₂ =>
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [add_mul, ha, hb]
      | single u r₁ =>
        simp only [MonoidAlgebra.single_mul_single, mul_assoc]
        rw [(associates_self_right_of_condB hB u w : (u * w) * w = u * (w * w))]

end Sufficiency

section MainTheorems

variable {L : Type u} [Loop L]

/-- Every ring-alternative loop is a Moufang loop. -/
theorem IsRALoop.isMoufang (hL : IsRALoop L) : IsMoufang L :=
  isMoufang_of_isAlternative_int (hL ℤ)

/-- In a ring-alternative loop, if a triple `u, v, w` associates, then all six permutations of
`u, v, w` associate (Chein–Goodaire condition (a)). -/
theorem IsRALoop.associates_perm (hL : IsRALoop L) {u v w : L} (h : Associates u v w) :
    Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
      Associates w u v ∧ Associates w v u :=
  associates_perm_of_int (hL ℤ) h

/-- In a ring-alternative loop, if a triple `u, v, w` fails to associate, then
`(u * v) * w = u * (w * v)` and `(u * v) * w = v * (u * w)` (Chein–Goodaire condition (b)). -/
theorem IsRALoop.mul_eq_of_not_associates (hL : IsRALoop L) {u v w : L} (h : ¬ Associates u v w) :
    (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w) :=
  mul_eq_of_not_associates_of_int (hL ℤ) h

/-- **Chein–Goodaire Theorem 1 (1986)**: a loop `L` is ring-alternative if and only if every
associating triple in `L` associates in all six orders and every nonassociating triple satisfies
`(u * v) * w = u * (w * v)` and `(u * v) * w = v * (u * w)`. -/
theorem isRALoop_iff_cheinGoodaire :
    IsRALoop L ↔
      (∀ u v w : L, Associates u v w →
        Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
          Associates w u v ∧ Associates w v u) ∧
      (∀ u v w : L, ¬ Associates u v w →
        (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w)) := by
  refine ⟨fun hL ↦ ⟨fun _ _ _ h ↦ hL.associates_perm h,
      fun _ _ _ h ↦ hL.mul_eq_of_not_associates h⟩, ?_⟩
  rintro ⟨hA, hB⟩ R _
  exact isAlternative_monoidAlgebra_of_condAB hA hB R

/-- If `L` is a ring-alternative loop, then its loop algebra `MonoidAlgebra R L` over any
commutative ring `R` in any universe is alternative. -/
theorem IsRALoop.isAlternative_monoidAlgebra (hL : IsRALoop L) (R : Type v) [CommRing R] :
    IsAlternative (MonoidAlgebra R L) := by
  obtain ⟨hA, hB⟩ := isRALoop_iff_cheinGoodaire.mp hL
  exact isAlternative_monoidAlgebra_of_condAB hA hB R

/-- A loop `L` is ring-alternative if and only if its integral loop ring `MonoidAlgebra ℤ L` is
alternative. -/
theorem isRALoop_iff_int : IsRALoop L ↔ IsAlternative (MonoidAlgebra ℤ L) :=
  ⟨fun hL ↦ hL ℤ, fun hInt ↦ isRALoop_iff_cheinGoodaire.mpr
    ⟨fun _ _ _ h ↦ associates_perm_of_int hInt h,
     fun _ _ _ h ↦ mul_eq_of_not_associates_of_int hInt h⟩⟩

/-- Specialized Chein–Goodaire criterion for a nonassociative loop `L`: `L` is a nonassociative RA
loop if and only if it satisfies Chein–Goodaire conditions (a) and (b) (and possesses a
nonassociating triple). -/
theorem isRALoop_iff_cheinGoodaire_of_not_mul_assoc
    (hna : ¬ ∀ u v w : L, (u * v) * w = u * (v * w)) :
    IsRALoop L ↔
      (∃ u v w : L, ¬ Associates u v w) ∧
      (∀ u v w : L, Associates u v w →
        Associates u w v ∧ Associates v u w ∧ Associates v w u ∧
          Associates w u v ∧ Associates w v u) ∧
      (∀ u v w : L, ¬ Associates u v w →
        (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w)) := by
  have hex : ∃ u v w : L, ¬ Associates u v w := by
    push Not at hna
    exact hna
  rw [isRALoop_iff_cheinGoodaire]
  exact ⟨fun h ↦ ⟨hex, h⟩, fun h ↦ h.2⟩

end MainTheorems

section ClosureProperties

private theorem isRALoop_of_mulEquiv {L₁ : Type u} {L₂ : Type v} [Loop L₁] [Loop L₂]
    (f : L₁ ≃* L₂) (hA : IsRALoop L₁) : IsRALoop L₂ := by
  rw [isRALoop_iff_cheinGoodaire] at hA ⊢
  obtain ⟨hA1, hA2⟩ := hA
  have assoc_iff : ∀ u v w : L₂, Associates u v w ↔ Associates (f.symm u) (f.symm v) (f.symm w) :=
    fun u v w ↦ by
      simp only [associates_iff, ← map_mul]
      exact ⟨fun h ↦ by simpa using congrArg f.symm h, fun h ↦ f.symm.injective h⟩
  refine ⟨fun u v w h ↦ ?_, fun u v w h ↦ ?_⟩
  · rw [assoc_iff] at h
    have hp := hA1 _ _ _ h
    rw [assoc_iff, assoc_iff, assoc_iff, assoc_iff, assoc_iff]
    exact hp
  · rw [assoc_iff] at h
    obtain ⟨h1, h2⟩ := hA2 _ _ _ h
    refine ⟨f.symm.injective ?_, f.symm.injective ?_⟩ <;> simpa only [map_mul]

/-- Being a ring-alternative loop is preserved across multiplicative equivalences of loops. -/
theorem MulEquiv.isRALoop_iff {L₁ : Type u} {L₂ : Type v} [Loop L₁] [Loop L₂] (e : L₁ ≃* L₂) :
    IsRALoop L₁ ↔ IsRALoop L₂ :=
  ⟨isRALoop_of_mulEquiv e, isRALoop_of_mulEquiv e.symm⟩

/-- Every associative group (viewed as a loop) is a ring-alternative loop. -/
theorem Group.isRALoop (G : Type*) [Group G] : IsRALoop G := by
  rw [isRALoop_iff_cheinGoodaire]
  refine ⟨fun u v w _ ↦ ?_, fun u v w h ↦ absurd (mul_assoc u v w) h⟩
  simp only [associates_iff, mul_assoc, and_self]

/-- The direct product `L × G` of a ring-alternative loop `L` with an abelian group `G` is a
ring-alternative loop. -/
theorem IsRALoop.prod_commGroup {L G : Type*} [Loop L] [CommGroup G] (hL : IsRALoop L) :
    IsRALoop (L × G) := by
  rw [isRALoop_iff_cheinGoodaire] at hL ⊢
  obtain ⟨hA, hB⟩ := hL
  have assoc_prod_iff : ∀ u v w : L × G, Associates u v w ↔ Associates u.1 v.1 w.1 := by
    rintro ⟨u1, g1⟩ ⟨v1, g2⟩ ⟨w1, g3⟩
    simp only [associates_iff, Prod.mk_mul_mk, Prod.mk.injEq, mul_assoc, and_true]
  refine ⟨fun u v w h ↦ ?_, fun u v w h ↦ ?_⟩
  · rw [assoc_prod_iff] at h
    have hp := hA u.1 v.1 w.1 h
    simp only [assoc_prod_iff]
    exact hp
  · rw [assoc_prod_iff] at h
    obtain ⟨h1, h2⟩ := hB u.1 v.1 w.1 h
    refine ⟨Prod.ext h1 ?_, Prod.ext h2 ?_⟩
    · simp only [Prod.snd_mul, mul_assoc, mul_comm w.2 v.2]
    · simp only [Prod.snd_mul, mul_assoc, mul_left_comm u.2 v.2 w.2]

end ClosureProperties

end CheinGoodaire

/-! ### Concrete Nonassociative and Separating Witnesses -/

namespace OctonionUnitLoop

private theorem octSignAux_assoc_iff_swap_right (bi bj bk : Bool) :
    ∀ qi qj qk : Fin 4,
      (xor (octSignAux bi qi bj qj) (octSignAux (xor bi bj) (qIdx qi qj) bk qk) =
        xor (octSignAux bj qj bk qk) (octSignAux bi qi (xor bj bk) (qIdx qj qk))) =
      (xor (octSignAux bi qi bk qk) (octSignAux (xor bi bk) (qIdx qi qk) bj qj) =
        xor (octSignAux bk qk bj qj) (octSignAux bi qi (xor bk bj) (qIdx qk qj))) := by
  cases bi <;> cases bj <;> cases bk <;> decide

private theorem octSignAux_assoc_iff_swap_left (bi bj bk : Bool) :
    ∀ qi qj qk : Fin 4,
      (xor (octSignAux bi qi bj qj) (octSignAux (xor bi bj) (qIdx qi qj) bk qk) =
        xor (octSignAux bj qj bk qk) (octSignAux bi qi (xor bj bk) (qIdx qj qk))) =
      (xor (octSignAux bj qj bi qi) (octSignAux (xor bj bi) (qIdx qj qi) bk qk) =
        xor (octSignAux bi qi bk qk) (octSignAux bj qj (xor bi bk) (qIdx qi qk))) := by
  cases bi <;> cases bj <;> cases bk <;> decide

private theorem octSignAux_not_assoc_imp (bi bj bk : Bool) :
    ∀ qi qj qk : Fin 4,
      xor (octSignAux bi qi bj qj) (octSignAux (xor bi bj) (qIdx qi qj) bk qk) ≠
        xor (octSignAux bj qj bk qk) (octSignAux bi qi (xor bj bk) (qIdx qj qk)) →
      xor (octSignAux bi qi bj qj) (octSignAux (xor bi bj) (qIdx qi qj) bk qk) =
        xor (octSignAux bk qk bj qj) (octSignAux bi qi (xor bk bj) (qIdx qk qj)) ∧
      xor (octSignAux bi qi bj qj) (octSignAux (xor bi bj) (qIdx qi qj) bk qk) =
        xor (octSignAux bi qi bk qk) (octSignAux bj qj (xor bi bk) (qIdx qi qk)) := by
  cases bi <;> cases bj <;> cases bk <;> decide

private theorem oct_ra_lhs_frame : ∀ s1 s2 s3 t1 t2 : Bool,
    xor (xor (xor (xor s1 s2) t1) s3) t2 = xor (xor s1 (xor s2 s3)) (xor t1 t2) := by
  decide

private theorem oct_ra_rhs_frame : ∀ s1 s2 s3 t1 t2 : Bool,
    xor (xor s1 (xor (xor s2 s3) t1)) t2 = xor (xor s1 (xor s2 s3)) (xor t1 t2) := by
  decide

private theorem oct_ra_rhs_swap_right_frame : ∀ s1 s2 s3 t1 t2 : Bool,
    xor (xor s1 (xor (xor s3 s2) t1)) t2 = xor (xor s1 (xor s2 s3)) (xor t1 t2) := by
  decide

private theorem oct_ra_rhs_swap_left_frame : ∀ s1 s2 s3 t1 t2 : Bool,
    xor (xor s2 (xor (xor s1 s3) t1)) t2 = xor (xor s1 (xor s2 s3)) (xor t1 t2) := by
  decide

private theorem octSign_eq_aux : ∀ i j : Fin 8,
    octSign i j = octSignAux (decide (4 ≤ i.val)) ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
      (decide (4 ≤ j.val)) ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩ := by
  decide

private theorem octIdx_hi_eq : ∀ i j : Fin 8,
    decide (4 ≤ (octIdx i j).val) = xor (decide (4 ≤ i.val)) (decide (4 ≤ j.val)) := by
  decide

private theorem octIdx_lo_eq : ∀ i j : Fin 8,
    (⟨(octIdx i j).val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
      qIdx ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩ := by
  decide

private theorem qIdx_assoc : ∀ a b c : Fin 4, qIdx (qIdx a b) c = qIdx a (qIdx b c) := by
  decide

private theorem octIdx_eq_of_hi_lo : ∀ i j : Fin 8,
    decide (4 ≤ i.val) = decide (4 ≤ j.val) →
    (⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩ →
    i = j := by
  decide

private theorem octIdx_assoc_eq (i j k : Fin 8) :
    octIdx (octIdx i j) k = octIdx i (octIdx j k) := by
  apply octIdx_eq_of_hi_lo
  · simp only [octIdx_hi_eq]
    cases decide (4 ≤ i.val) <;> cases decide (4 ≤ j.val) <;> cases decide (4 ≤ k.val) <;> rfl
  · simp only [octIdx_lo_eq]
    exact qIdx_assoc _ _ _

private theorem octIdx_comm_eq : ∀ i j : Fin 8, octIdx i j = octIdx j i := by
  decide

private theorem associates_iff_octSign (u v w : OctonionUnitLoop) :
    Associates u v w ↔
      xor (octSign u.idx v.idx) (octSign (octIdx u.idx v.idx) w.idx) =
        xor (octSign v.idx w.idx) (octSign u.idx (octIdx v.idx w.idx)) := by
  rw [associates_iff, OctonionUnitLoop.ext_iff]
  simp only [mul_neg, mul_idx, octIdx_assoc_eq, and_true, oct_ra_lhs_frame, oct_ra_rhs_frame]
  constructor
  · intro h
    have h' := congrArg (xor (xor u.neg (xor v.neg w.neg))) h
    have hcancel : ∀ a b : Bool, xor a (xor a b) = b := by decide
    rwa [hcancel, hcancel] at h'
  · intro h
    rw [h]

/-- The `16`-element Cayley–Dickson octonion unit loop `Loop.OctonionUnitLoop` is a
ring-alternative loop. -/
theorem isRALoop : IsRALoop OctonionUnitLoop := by
  have hswapR : ∀ u v w : OctonionUnitLoop, Associates u v w → Associates u w v := by
    intro u v w h
    rw [associates_iff_octSign] at h ⊢
    simp only [octSign_eq_aux, octIdx_hi_eq, octIdx_lo_eq] at h ⊢
    have heq := octSignAux_assoc_iff_swap_right
      (decide (4 ≤ u.idx.val)) (decide (4 ≤ v.idx.val)) (decide (4 ≤ w.idx.val))
      ⟨u.idx.val % 4, Nat.mod_lt _ (by omega)⟩
      ⟨v.idx.val % 4, Nat.mod_lt _ (by omega)⟩
      ⟨w.idx.val % 4, Nat.mod_lt _ (by omega)⟩
    exact Eq.mp heq h
  have hswapL : ∀ u v w : OctonionUnitLoop, Associates u v w → Associates v u w := by
    intro u v w h
    rw [associates_iff_octSign] at h ⊢
    simp only [octSign_eq_aux, octIdx_hi_eq, octIdx_lo_eq] at h ⊢
    have heq := octSignAux_assoc_iff_swap_left
      (decide (4 ≤ u.idx.val)) (decide (4 ≤ v.idx.val)) (decide (4 ≤ w.idx.val))
      ⟨u.idx.val % 4, Nat.mod_lt _ (by omega)⟩
      ⟨v.idx.val % 4, Nat.mod_lt _ (by omega)⟩
      ⟨w.idx.val % 4, Nat.mod_lt _ (by omega)⟩
    exact Eq.mp heq h
  rw [isRALoop_iff_cheinGoodaire]
  refine ⟨fun u v w h ↦ ?_, fun u v w h ↦ ?_⟩
  · have huwv := hswapR u v w h
    have hvuw := hswapL u v w h
    have hvwu := hswapR v u w hvuw
    have hwuv := hswapL u w v huwv
    have hwvu := hswapL v w u hvwu
    exact ⟨huwv, hvuw, hvwu, hwuv, hwvu⟩
  · rw [associates_iff_octSign] at h
    simp only [octSign_eq_aux, octIdx_hi_eq, octIdx_lo_eq] at h
    obtain ⟨h1, h2⟩ := octSignAux_not_assoc_imp
      (decide (4 ≤ u.idx.val)) (decide (4 ≤ v.idx.val)) (decide (4 ≤ w.idx.val))
      ⟨u.idx.val % 4, Nat.mod_lt _ (by omega)⟩
      ⟨v.idx.val % 4, Nat.mod_lt _ (by omega)⟩
      ⟨w.idx.val % 4, Nat.mod_lt _ (by omega)⟩ h
    refine ⟨OctonionUnitLoop.ext ?_ ?_, OctonionUnitLoop.ext ?_ ?_⟩
    · simp only [mul_neg, mul_idx, oct_ra_lhs_frame, oct_ra_rhs_swap_right_frame]
      simp only [octSign_eq_aux, octIdx_hi_eq, octIdx_lo_eq]
      rw [h1]
    · simp only [mul_idx, octIdx_assoc_eq, octIdx_comm_eq w.idx v.idx]
    · simp only [mul_neg, mul_idx, oct_ra_lhs_frame, oct_ra_rhs_swap_left_frame]
      simp only [octSign_eq_aux, octIdx_hi_eq, octIdx_lo_eq]
      rw [h2]
    · simp only [mul_idx, ← octIdx_assoc_eq, octIdx_comm_eq u.idx v.idx]

end OctonionUnitLoop

/-! ### Chein's Moufang Double `M(G, 2)` and Separating Moufang Non-RA Witness -/

/-- **Chein's Moufang double** `M(G, 2)` of a group `G`, carried by `G × Bool` with multiplication:
- `(g, false) * (h, false) = (g * h, false)`,
- `(g, false) * (h, true) = (h * g, true)`,
- `(g, true) * (h, false) = (g * h⁻¹, true)`,
- `(g, true) * (h, true) = (h⁻¹ * g, false)`.

For any nonabelian group `G` whose involution fails to be central, `CheinMoufangDouble G` is a
Moufang loop; when `G` is not a Hamiltonian/abelian 2-constrained Chein group (for instance
`G = S₃`), `CheinMoufangDouble G` is Moufang yet not ring-alternative. -/
@[ext]
structure CheinMoufangDouble (G : Type*) where
  /-- Group coordinate in `G`. -/
  fst : G
  /-- Twist bit in `Bool` (`false` for `G`, `true` for `G u`). -/
  snd : Bool
  deriving DecidableEq

namespace CheinMoufangDouble

section EquivFintype

variable {G : Type*}

/-- Canonical equivalence between `CheinMoufangDouble G` and `G × Bool`. -/
def equivProd : CheinMoufangDouble G ≃ G × Bool where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Forward evaluation of `CheinMoufangDouble.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (x : CheinMoufangDouble G) : equivProd x = (x.fst, x.snd) :=
  rfl

/-- Inverse evaluation of `CheinMoufangDouble.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : G × Bool) : equivProd.symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- Finite type instance on `CheinMoufangDouble G` induced by `G × Bool`. -/
instance instFintype [Fintype G] : Fintype (CheinMoufangDouble G) :=
  Fintype.ofEquiv (G × Bool) equivProd.symm

/-- `CheinMoufangDouble G` is nontrivial for any inhabited type `G`. -/
instance instNontrivial [One G] : Nontrivial (CheinMoufangDouble G) :=
  ⟨⟨⟨1, false⟩, ⟨1, true⟩, fun h ↦ by cases h⟩⟩

end EquivFintype

section GroupStructure

variable {G : Type*} [Group G]

/-- Identity element `(1, false)` on `CheinMoufangDouble G`. -/
instance instOne : One (CheinMoufangDouble G) where
  one := ⟨1, false⟩

/-- Multiplication on `CheinMoufangDouble G`. -/
instance instMul : Mul (CheinMoufangDouble G) where
  mul x y :=
    match x.snd, y.snd with
    | false, false => ⟨x.fst * y.fst, false⟩
    | false, true => ⟨y.fst * x.fst, true⟩
    | true, false => ⟨x.fst * y.fst⁻¹, true⟩
    | true, true => ⟨y.fst⁻¹ * x.fst, false⟩

/-- Group coordinate of `1` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem one_fst : (1 : CheinMoufangDouble G).fst = 1 := rfl

/-- Twist bit of `1` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem one_snd : (1 : CheinMoufangDouble G).snd = false := rfl

/-- Constructor form of `1` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem one_eq_mk : (1 : CheinMoufangDouble G) = ⟨1, false⟩ := rfl

/-- Multiplication of `(g, false)` and `(h, false)` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem mul_false_false (g h : G) :
    (⟨g, false⟩ : CheinMoufangDouble G) * ⟨h, false⟩ = ⟨g * h, false⟩ := rfl

/-- Multiplication of `(g, false)` and `(h, true)` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem mul_false_true (g h : G) :
    (⟨g, false⟩ : CheinMoufangDouble G) * ⟨h, true⟩ = ⟨h * g, true⟩ := rfl

/-- Multiplication of `(g, true)` and `(h, false)` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem mul_true_false (g h : G) :
    (⟨g, true⟩ : CheinMoufangDouble G) * ⟨h, false⟩ = ⟨g * h⁻¹, true⟩ := rfl

/-- Multiplication of `(g, true)` and `(h, true)` in `CheinMoufangDouble G`. -/
@[simp, grind =]
theorem mul_true_true (g h : G) :
    (⟨g, true⟩ : CheinMoufangDouble G) * ⟨h, true⟩ = ⟨h⁻¹ * g, false⟩ := rfl

/-- Left division `ldiv x y` on `CheinMoufangDouble G`. -/
def ldiv (x y : CheinMoufangDouble G) : CheinMoufangDouble G :=
  match x.snd, y.snd with
  | false, false => ⟨x.fst⁻¹ * y.fst, false⟩
  | false, true => ⟨y.fst * x.fst⁻¹, true⟩
  | true, false => ⟨x.fst * y.fst⁻¹, true⟩
  | true, true => ⟨y.fst⁻¹ * x.fst, false⟩

/-- Right division `rdiv x y` on `CheinMoufangDouble G`. -/
def rdiv (x y : CheinMoufangDouble G) : CheinMoufangDouble G :=
  match x.snd, y.snd with
  | false, false => ⟨x.fst * y.fst⁻¹, false⟩
  | false, true => ⟨y.fst * x.fst, true⟩
  | true, false => ⟨x.fst * y.fst, true⟩
  | true, true => ⟨y.fst⁻¹ * x.fst, false⟩

/-- Loop structure on Chein's Moufang double `CheinMoufangDouble G` for any group `G`. -/
instance instLoop : Loop (CheinMoufangDouble G) where
  ldiv := ldiv
  rdiv := rdiv
  one_mul x := by
    rcases x with ⟨g, (_ | _)⟩ <;> simp
  mul_one x := by
    rcases x with ⟨g, (_ | _)⟩ <;> simp
  mul_ldiv_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [ldiv]
  ldiv_mul_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [ldiv]
  rdiv_mul_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [rdiv]
  mul_rdiv_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [rdiv]

/-- Chein's theorem: for every group `G`, `CheinMoufangDouble G` is a Moufang loop. -/
theorem isMoufang : IsMoufang (CheinMoufangDouble G) := by
  rw [isMoufang_iff]
  rintro ⟨x, (_ | _)⟩ ⟨y, (_ | _)⟩ ⟨z, (_ | _)⟩ <;>
    simp [mul_assoc]

end GroupStructure

/-- Chein's `12`-element Moufang double `CheinMoufangDouble (Equiv.Perm (Fin 3))` is not
associative. -/
theorem not_mul_assoc_perm_fin3 :
    ¬ ∀ u v w : CheinMoufangDouble (Equiv.Perm (Fin 3)), (u * v) * w = u * (v * w) := by
  intro hassoc
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h1 := congrArg CheinMoufangDouble.fst
    (hassoc ⟨σ, false⟩ ⟨τ, false⟩ ⟨1, true⟩)
  have hfst : σ * τ = τ * σ := by simpa using h1
  have heval := Equiv.Perm.ext_iff.mp hfst 0
  revert heval
  decide

/-- Chein's `12`-element Moufang double `CheinMoufangDouble (Equiv.Perm (Fin 3))` is not a
ring-alternative loop: its underlying group `S₃` contains noncommuting elements whose product is not
fixed under inversion, violating Chein–Goodaire condition (b). -/
theorem not_isRALoop_perm_fin3 : ¬ IsRALoop (CheinMoufangDouble (Equiv.Perm (Fin 3))) := by
  intro hRA
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let u : CheinMoufangDouble (Equiv.Perm (Fin 3)) := ⟨σ, false⟩
  let v : CheinMoufangDouble (Equiv.Perm (Fin 3)) := ⟨τ, false⟩
  let w : CheinMoufangDouble (Equiv.Perm (Fin 3)) := ⟨1, true⟩
  have hnot : ¬ Associates u v w := by
    rw [associates_iff]
    intro hassoc
    have hfst : σ * τ = τ * σ := by
      have h1 := congrArg CheinMoufangDouble.fst hassoc
      simpa [u, v, w] using h1
    have heval := Equiv.Perm.ext_iff.mp hfst 0
    revert heval
    decide
  have hcondB := (hRA.mul_eq_of_not_associates hnot).1
  have hfst : σ * τ = τ⁻¹ * σ := by
    have h1 := congrArg CheinMoufangDouble.fst hcondB
    simpa [u, v, w] using h1
  have heval := Equiv.Perm.ext_iff.mp hfst 0
  revert heval
  decide

end CheinMoufangDouble

/-- There exists a finite Moufang loop (of order `12`) that is not a ring-alternative loop,
strictly separating the variety of Moufang loops from RA loops. -/
theorem exists_fintype_isMoufang_and_not_isRALoop :
    ∃ (L : Type) (_ : Loop L) (_ : Fintype L), IsMoufang L ∧ ¬ IsRALoop L :=
  ⟨CheinMoufangDouble (Equiv.Perm (Fin 3)), inferInstance, inferInstance,
    CheinMoufangDouble.isMoufang, CheinMoufangDouble.not_isRALoop_perm_fin3⟩

end Loop
