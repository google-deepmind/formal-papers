module

public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Ideal.Maps


/-!
# Subtractive Ideals, `k`-Closure, and Bourne Quotient Semirings

In a general unital semiring `R`, distinct semiring congruences can share the same zero congruence
class, and arbitrary ideals need not arise as kernels of semiring homomorphisms. Following Bourne
and Golan, the ideals occurring as kernels of semiring homomorphisms are precisely subtractive
ideals (traditionally called `k`-ideals), every left ideal admits a canonical subtractive closure
(`k`-closure), and every two-sided ideal `I` induces the Bourne congruence `I.bourneCon` whose
quotient semiring `I.BourneQuotient` has kernel equal to `I.subtractiveClosure`.

## Main declarations

* `Ideal.IsSubtractive`: mixin predicate for subtractive left ideals (`x + y ∈ I → y ∈ I → x ∈ I`).
* `Ideal.subtractiveClosure`: the smallest subtractive left ideal containing `I`, with carrier
  `{x : R | ∃ y ∈ I, x + y ∈ I}`.
* `Ideal.subtractiveClosureOperator`: the bundled `ClosureOperator (Ideal R)` sending `I` to
  `I.subtractiveClosure`, whose closed elements are precisely the subtractive ideals.
* `Ideal.bourneCon`: the Bourne ring congruence on a semiring `R` attached to a two-sided ideal `I`,
  relating `a` and `b` when `∃ u ∈ I, ∃ v ∈ I, a + u = b + v`.
* `Ideal.BourneQuotient`: the Bourne quotient semiring `I.bourneCon.Quotient`, equipped with
  canonical projection `Ideal.BourneQuotient.mk`, universal lift `Ideal.BourneQuotient.lift`,
  functorial map `Ideal.BourneQuotient.map`, and canonical isomorphism
  `Ideal.BourneQuotient.equivSubtractiveClosure`.
* `RingHom.IsBourneRegular`: mixin predicate for Bourne-regular (`k`-regular) semiring
  homomorphisms (`f a = f b → (RingHom.ker f).bourneCon a b`).
* `Ideal.BourneQuotient.quotientKerEquivOfSurjective`: Bourne's First Isomorphism Theorem
  `(RingHom.ker f).BourneQuotient ≃+* S` for surjective Bourne-regular semiring homomorphisms.

## References

* Jawad Abuhlail, Rangga Ganzar Noegraha, *Flat Semimodules & von Neumann Regular Semirings*,
  arXiv:1907.07047 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Ideal

/-! ### Subtractive ideals (`k`-ideals) -/

section IsSubtractiveSemiring

variable {R : Type*} [Semiring R]

/-- A left ideal `I` of a semiring `R` is subtractive (traditionally called a `k`-ideal) if
`x + y ∈ I` and `y ∈ I` imply `x ∈ I` for all `x, y : R`. -/
class IsSubtractive (I : Ideal R) : Prop where
  /-- If `x + y ∈ I` and `y ∈ I`, then `x ∈ I`. -/
  mem_of_add_mem {x y : R} : x + y ∈ I → y ∈ I → x ∈ I

/-- Characterization of subtractive left ideals by right cancellation of membership under `+`. -/
@[simp, grind =]
theorem isSubtractive_iff {I : Ideal R} :
    I.IsSubtractive ↔ ∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I :=
  ⟨fun h _ _ hxy hy ↦ h.mem_of_add_mem hxy hy, fun h ↦ ⟨fun hxy hy ↦ h hxy hy⟩⟩

/-- In a subtractive left ideal `I`, `x + y ∈ I` and `y ∈ I` imply `x ∈ I`. -/
theorem mem_of_add_mem_right {I : Ideal R} [I.IsSubtractive] {x y : R}
    (hxy : x + y ∈ I) (hy : y ∈ I) : x ∈ I :=
  IsSubtractive.mem_of_add_mem hxy hy

/-- In a subtractive left ideal `I`, `x + y ∈ I` and `x ∈ I` imply `y ∈ I`. -/
theorem mem_of_add_mem_left {I : Ideal R} [I.IsSubtractive] {x y : R}
    (hxy : x + y ∈ I) (hx : x ∈ I) : y ∈ I :=
  IsSubtractive.mem_of_add_mem (add_comm x y ▸ hxy) hx

/-- For `y ∈ I` in a subtractive left ideal `I`, `x + y ∈ I` holds if and only if `x ∈ I`. -/
theorem IsSubtractive.add_mem_iff_left {I : Ideal R} [I.IsSubtractive] {x y : R} (hy : y ∈ I) :
    x + y ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ mem_of_add_mem_right h hy, fun h ↦ I.add_mem h hy⟩

/-- For `x ∈ I` in a subtractive left ideal `I`, `x + y ∈ I` holds if and only if `y ∈ I`. -/
theorem IsSubtractive.add_mem_iff_right {I : Ideal R} [I.IsSubtractive] {x y : R} (hx : x ∈ I) :
    x + y ∈ I ↔ y ∈ I :=
  ⟨fun h ↦ mem_of_add_mem_left h hx, fun h ↦ I.add_mem hx h⟩

/-- The zero ideal of any semiring is subtractive, without any additive cancellation assumption. -/
instance instIsSubtractiveBot : (⊥ : Ideal R).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [Submodule.mem_bot] at hxy hy ⊢
    rw [hy, add_zero] at hxy
    exact hxy

/-- The unit ideal of any semiring is subtractive. -/
instance instIsSubtractiveTop : (⊤ : Ideal R).IsSubtractive where
  mem_of_add_mem _ _ := trivial

/-- The intersection of two subtractive left ideals is subtractive. -/
instance instIsSubtractiveInf (I J : Ideal R) [I.IsSubtractive] [J.IsSubtractive] :
    (I ⊓ J).IsSubtractive where
  mem_of_add_mem hxy hy :=
    ⟨mem_of_add_mem_right hxy.1 hy.1, mem_of_add_mem_right hxy.2 hy.2⟩

/-- An indexed infimum of subtractive left ideals is subtractive. -/
instance instIsSubtractiveIInf {ι : Sort*} (K : ι → Ideal R) [∀ i, (K i).IsSubtractive] :
    (⨅ i, K i).IsSubtractive where
  mem_of_add_mem hxy hy :=
    (Submodule.mem_iInf K).mpr fun i ↦
      mem_of_add_mem_right ((Submodule.mem_iInf K).mp hxy i) ((Submodule.mem_iInf K).mp hy i)

/-- The infimum of any set of subtractive left ideals is subtractive. -/
theorem isSubtractive_sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, I.IsSubtractive) :
    (sInf S).IsSubtractive where
  mem_of_add_mem hxy hy :=
    Submodule.mem_sInf.mpr fun I hI ↦
      have := hS I hI
      mem_of_add_mem_right (Submodule.mem_sInf.mp hxy I hI) (Submodule.mem_sInf.mp hy I hI)

end IsSubtractiveSemiring

section IsSubtractiveRing

variable {R : Type*} [Ring R]

/-- Over a ring, every left ideal is subtractive. -/
instance instIsSubtractiveOfRing (I : Ideal R) : I.IsSubtractive where
  mem_of_add_mem hxy hy := (I.add_mem_iff_left hy).mp hxy

end IsSubtractiveRing

section IsSubtractiveMaps

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Preimages of subtractive left ideals under semiring homomorphisms are subtractive. -/
instance instIsSubtractiveComap (f : R →+* S) (I : Ideal S) [I.IsSubtractive] :
    (I.comap f).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [mem_comap] at hxy hy ⊢
    rw [map_add] at hxy
    exact mem_of_add_mem_right hxy hy

end IsSubtractiveMaps

end Ideal

namespace RingHom

section IsSubtractiveKer

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The kernel of any semiring homomorphism is a subtractive ideal. -/
instance instIsSubtractiveKer (f : R →+* S) : (RingHom.ker f).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [RingHom.mem_ker] at hxy hy ⊢
    rw [map_add, hy, add_zero] at hxy
    exact hxy

end IsSubtractiveKer

end RingHom

namespace Ideal

section NatWitnesses

/-- Every principal ideal `Ideal.span {n}` of `ℕ` is subtractive. -/
instance instIsSubtractiveSpanSingletonNat (n : ℕ) : (Ideal.span ({n} : Set ℕ)).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [mem_span_singleton] at hxy hy ⊢
    exact (Nat.dvd_add_iff_left hy).mpr hxy

/-- In `ℕ`, the principal ideal `2ℕ` generated by `{2}` is subtractive. -/
theorem isSubtractive_span_singleton_two : (Ideal.span ({2} : Set ℕ)).IsSubtractive :=
  inferInstance

/-- Auxiliary ideal `{0} ∪ {n : ℕ | 2 ≤ n}` used to separate `1` from `Ideal.span {2, 3}`. -/
private def zeroOrGeTwoIdeal : Ideal ℕ where
  carrier := {n : ℕ | n = 0 ∨ 2 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  smul_mem' := by
    rintro c x (rfl | hx)
    · exact Or.inl (mul_zero c)
    · rcases c with _ | c
      · exact Or.inl (zero_mul x)
      · exact Or.inr (le_trans hx (Nat.le_mul_of_pos_left x (Nat.succ_pos c)))

/-- In `ℕ`, the ideal generated by `{2, 3}` is not subtractive: `1 + 2 = 3` and `2` belong to the
ideal, whereas `1` does not. -/
theorem not_isSubtractive_span_two_three : ¬ (Ideal.span ({2, 3} : Set ℕ)).IsSubtractive := by
  intro h
  have h2 : (2 : ℕ) ∈ Ideal.span ({2, 3} : Set ℕ) := subset_span (by simp)
  have h3 : (1 : ℕ) + 2 ∈ Ideal.span ({2, 3} : Set ℕ) := subset_span (by simp)
  have h1 : (1 : ℕ) ∈ Ideal.span ({2, 3} : Set ℕ) := h.mem_of_add_mem h3 h2
  have hle : Ideal.span ({2, 3} : Set ℕ) ≤ zeroOrGeTwoIdeal := by
    rw [span_le]
    rintro x (rfl | rfl)
    · exact Or.inr le_rfl
    · exact Or.inr (by decide)
  rcases hle h1 with h10 | h12 <;> omega

/-- Non-vacuity witness: there exists a subtractive ideal of `ℕ`. -/
theorem exists_isSubtractive_nat : ∃ I : Ideal ℕ, I.IsSubtractive :=
  ⟨Ideal.span {2}, isSubtractive_span_singleton_two⟩

/-- Non-tautology witness: there exists a non-subtractive ideal of `ℕ`. -/
theorem exists_not_isSubtractive_nat : ∃ I : Ideal ℕ, ¬ I.IsSubtractive :=
  ⟨Ideal.span {2, 3}, not_isSubtractive_span_two_three⟩

end NatWitnesses

/-! ### The `k`-closure (`subtractiveClosure`) operator -/

section SubtractiveClosure

variable {R : Type*} [Semiring R]

/-- The subtractive closure (`k`-closure) of a left ideal `I` of a semiring `R`, consisting of all
`x : R` such that `x + y ∈ I` for some `y ∈ I`. -/
def subtractiveClosure (I : Ideal R) : Ideal R where
  carrier := {x : R | ∃ y ∈ I, x + y ∈ I}
  zero_mem' := ⟨0, I.zero_mem, by rw [zero_add]; exact I.zero_mem⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩
    refine ⟨y₁ + y₂, I.add_mem hy₁ hy₂, ?_⟩
    rw [add_add_add_comm x₁ x₂ y₁ y₂]
    exact I.add_mem hx₁ hx₂
  smul_mem' := by
    rintro r x ⟨y, hy, hxy⟩
    refine ⟨r * y, I.mul_mem_left r hy, ?_⟩
    change r * x + r * y ∈ I
    rw [← mul_add]
    exact I.mul_mem_left r hxy

/-- Carrier characterization of `Ideal.subtractiveClosure`. -/
theorem subtractiveClosure_def (I : Ideal R) :
    (I.subtractiveClosure : Set R) = {x : R | ∃ y ∈ I, x + y ∈ I} :=
  (rfl)

/-- An element `x` belongs to `I.subtractiveClosure` if and only if `x + y ∈ I` for some `y ∈ I`. -/
@[simp, grind =]
theorem mem_subtractiveClosure_iff {I : Ideal R} {x : R} :
    x ∈ I.subtractiveClosure ↔ ∃ y ∈ I, x + y ∈ I :=
  Iff.rfl

/-- Every left ideal is contained in its subtractive closure. -/
theorem le_subtractiveClosure {I : Ideal R} : I ≤ I.subtractiveClosure :=
  fun x hx ↦ ⟨0, I.zero_mem, by rwa [add_zero]⟩

/-- The subtractive closure of any left ideal is subtractive. -/
instance instIsSubtractiveSubtractiveClosure (I : Ideal R) :
    I.subtractiveClosure.IsSubtractive where
  mem_of_add_mem {x z} hxz hz := by
    obtain ⟨y₁, hy₁, h₁⟩ := hxz
    obtain ⟨y₂, hy₂, h₂⟩ := hz
    refine ⟨(z + y₂) + y₁, I.add_mem h₂ hy₁, ?_⟩
    have hEq : x + ((z + y₂) + y₁) = ((x + z) + y₁) + y₂ := by ac_rfl
    rw [hEq]
    exact I.add_mem h₁ hy₂

/-- `I.subtractiveClosure` is the smallest subtractive left ideal containing `I`. -/
theorem subtractiveClosure_minimal {I K : Ideal R} (hIK : I ≤ K) (hK : K.IsSubtractive) :
    I.subtractiveClosure ≤ K := by
  rintro x ⟨y, hy, hxy⟩
  exact hK.mem_of_add_mem (hIK hxy) (hIK hy)

/-- For a subtractive left ideal `K`, `I.subtractiveClosure ≤ K` holds iff `I ≤ K`. -/
@[simp]
theorem subtractiveClosure_le_iff {I K : Ideal R} [K.IsSubtractive] :
    I.subtractiveClosure ≤ K ↔ I ≤ K :=
  ⟨le_subtractiveClosure.trans, fun hIK ↦ subtractiveClosure_minimal hIK inferInstance⟩

/-- The subtractive closure operation `I ↦ I.subtractiveClosure` is monotone. -/
@[gcongr, mono]
theorem subtractiveClosure_mono : Monotone (subtractiveClosure (R := R)) :=
  fun _ _ hIJ ↦ subtractiveClosure_minimal (hIJ.trans le_subtractiveClosure) inferInstance

/-- Taking the subtractive closure of a subtractive left ideal returns the ideal itself. -/
@[simp]
theorem subtractiveClosure_eq_self {I : Ideal R} [I.IsSubtractive] :
    I.subtractiveClosure = I :=
  le_antisymm (subtractiveClosure_minimal le_rfl inferInstance) le_subtractiveClosure

/-- The subtractive closure operator is idempotent. -/
@[grind =]
theorem subtractiveClosure_idem {I : Ideal R} :
    I.subtractiveClosure.subtractiveClosure = I.subtractiveClosure :=
  subtractiveClosure_eq_self

/-- A left ideal equals its subtractive closure if and only if it is subtractive. -/
theorem subtractiveClosure_eq_self_iff {I : Ideal R} :
    I.subtractiveClosure = I ↔ I.IsSubtractive :=
  ⟨fun h ↦ h ▸ inferInstanceAs I.subtractiveClosure.IsSubtractive,
    fun h ↦ @subtractiveClosure_eq_self R _ I h⟩

variable (R) in
/-- The subtractive closure (`k`-closure) bundled as a `ClosureOperator` on `Ideal R`, whose closed
elements are precisely the subtractive left ideals. -/
def subtractiveClosureOperator : ClosureOperator (Ideal R) :=
  ClosureOperator.ofPred subtractiveClosure IsSubtractive (fun _ ↦ le_subtractiveClosure)
    instIsSubtractiveSubtractiveClosure fun _ _ hIK hK ↦ subtractiveClosure_minimal hIK hK

/-- Applying `Ideal.subtractiveClosureOperator R` to `I` computes `I.subtractiveClosure`. -/
@[simp, grind =]
theorem subtractiveClosureOperator_apply (I : Ideal R) :
    subtractiveClosureOperator R I = I.subtractiveClosure :=
  (rfl)

/-- The closed elements of `Ideal.subtractiveClosureOperator R` are the subtractive left ideals. -/
theorem isClosed_subtractiveClosureOperator_iff {I : Ideal R} :
    (subtractiveClosureOperator R).IsClosed I ↔ I.IsSubtractive :=
  Iff.rfl

/-- If `I` is a two-sided ideal of `R`, then `I.subtractiveClosure` is also two-sided. -/
instance instIsTwoSidedSubtractiveClosure (I : Ideal R) [I.IsTwoSided] :
    I.subtractiveClosure.IsTwoSided where
  mul_mem_of_left {x} r hx := by
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨y * r, I.mul_mem_right r hy, ?_⟩
    rw [← add_mul]
    exact I.mul_mem_right r hxy

end SubtractiveClosure

/-! ### Bourne congruence and Bourne quotient semiring -/

section BourneConSemiring

variable {R : Type*} [Semiring R]

/-- The Bourne ring congruence on a semiring `R` induced by a two-sided ideal `I`, relating `a` and
`b` precisely when `a + u = b + v` for some `u, v ∈ I`. -/
def bourneCon (I : Ideal R) [I.IsTwoSided] : RingCon R where
  r a b := ∃ u ∈ I, ∃ v ∈ I, a + u = b + v
  iseqv :=
    { refl a := ⟨0, I.zero_mem, 0, I.zero_mem, rfl⟩
      symm := fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩
      trans := by
        rintro a b c ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
        refine ⟨u₁ + u₂, I.add_mem hu₁ hu₂, v₂ + v₁, I.add_mem hv₂ hv₁, ?_⟩
        calc a + (u₁ + u₂)
            = (a + u₁) + u₂ := (add_assoc a u₁ u₂).symm
          _ = (b + v₁) + u₂ := by rw [h₁]
          _ = (b + u₂) + v₁ := by ac_rfl
          _ = (c + v₂) + v₁ := by rw [h₂]
          _ = c + (v₂ + v₁) := add_assoc c v₂ v₁ }
  add' := by
    rintro a₁ b₁ a₂ b₂ ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
    refine ⟨u₁ + u₂, I.add_mem hu₁ hu₂, v₁ + v₂, I.add_mem hv₁ hv₂, ?_⟩
    calc (a₁ + a₂) + (u₁ + u₂)
        = (a₁ + u₁) + (a₂ + u₂) := add_add_add_comm a₁ a₂ u₁ u₂
      _ = (b₁ + v₁) + (b₂ + v₂) := by rw [h₁, h₂]
      _ = (b₁ + b₂) + (v₁ + v₂) := (add_add_add_comm b₁ b₂ v₁ v₂).symm
  mul' := by
    rintro a₁ b₁ a₂ b₂ ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
    refine ⟨a₁ * u₂ + u₁ * a₂ + u₁ * u₂,
      I.add_mem (I.add_mem (I.mul_mem_left a₁ hu₂) (I.mul_mem_right a₂ hu₁))
        (I.mul_mem_left u₁ hu₂),
      b₁ * v₂ + v₁ * b₂ + v₁ * v₂,
      I.add_mem (I.add_mem (I.mul_mem_left b₁ hv₂) (I.mul_mem_right b₂ hv₁))
        (I.mul_mem_left v₁ hv₂), ?_⟩
    have expand (x y z w : R) :
        (x + y) * (z + w) = x * z + (x * w + y * z + y * w) := by
      rw [add_mul, mul_add, mul_add]
      ac_rfl
    calc a₁ * a₂ + (a₁ * u₂ + u₁ * a₂ + u₁ * u₂)
        = (a₁ + u₁) * (a₂ + u₂) := (expand a₁ u₁ a₂ u₂).symm
      _ = (b₁ + v₁) * (b₂ + v₂) := by rw [h₁, h₂]
      _ = b₁ * b₂ + (b₁ * v₂ + v₁ * b₂ + v₁ * v₂) := expand b₁ v₁ b₂ v₂

/-- Underlying relation of `Ideal.bourneCon`. -/
theorem bourneCon_def (I : Ideal R) [I.IsTwoSided] :
    ⇑I.bourneCon = fun a b ↦ ∃ u ∈ I, ∃ v ∈ I, a + u = b + v :=
  (rfl)

/-- Two elements `a, b : R` are related by `I.bourneCon` iff `a + u = b + v` for some `u, v ∈ I`. -/
@[simp, grind =]
theorem bourneCon_rel_iff {I : Ideal R} [I.IsTwoSided] {a b : R} :
    I.bourneCon a b ↔ ∃ u ∈ I, ∃ v ∈ I, a + u = b + v :=
  Iff.rfl

/-- Equal two-sided ideals induce equal Bourne congruences. -/
@[congr]
theorem bourneCon_congr {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided] (h : I = J) :
    I.bourneCon = J.bourneCon :=
  RingCon.ext fun _ _ ↦ by simp [h]

/-- Inclusion of two-sided ideals induces inclusion of their Bourne congruences. -/
theorem bourneCon_mono {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided] (hIJ : I ≤ J) :
    I.bourneCon ≤ J.bourneCon :=
  fun _ _ ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hIJ hu, v, hIJ hv, h⟩

/-- The Bourne congruence of the zero ideal is the equality congruence `⊥`. -/
@[simp]
theorem bourneCon_bot : (⊥ : Ideal R).bourneCon = ⊥ := by
  ext a b
  simp

/-- The Bourne congruence of the unit ideal is the universal congruence `⊤`. -/
@[simp]
theorem bourneCon_top : (⊤ : Ideal R).bourneCon = ⊤ := by
  ext a b
  simp only [bourneCon_rel_iff, Submodule.mem_top, true_and, RingCon.coe_top, Pi.top_apply,
    Prop.top_eq_true, iff_true]
  exact ⟨b, a, add_comm a b⟩

/-- Replacing a two-sided ideal `I` by its subtractive closure leaves its Bourne congruence
unchanged. -/
@[simp]
theorem subtractiveClosure_bourneCon {I : Ideal R} [I.IsTwoSided] :
    I.subtractiveClosure.bourneCon = I.bourneCon := by
  refine le_antisymm ?_ (bourneCon_mono le_subtractiveClosure)
  rintro a b ⟨u, ⟨u', hu', hu⟩, v, ⟨v', hv', hv⟩, hab⟩
  refine ⟨(u + u') + v', I.add_mem hu hv', (v + v') + u', I.add_mem hv hu', ?_⟩
  calc a + ((u + u') + v')
      = (a + u) + (u' + v') := by ac_rfl
    _ = (b + v) + (u' + v') := by rw [hab]
    _ = b + ((v + v') + u') := by ac_rfl

/-- The Bourne quotient semiring `R / ≡_I` of a semiring `R` by a two-sided ideal `I`, defined as
the quotient of `R` by `I.bourneCon`. It inherits `Semiring` (and `CommSemiring` when `R` is
commutative) from `RingCon.Quotient`. -/
abbrev BourneQuotient (I : Ideal R) [I.IsTwoSided] : Type _ :=
  I.bourneCon.Quotient

end BourneConSemiring

section BourneConRing

variable {R : Type*} [Ring R]

/-- Over a ring, the Bourne congruence of a two-sided ideal `I` coincides with `a - b ∈ I`. -/
theorem bourneCon_iff_sub_mem {I : Ideal R} [I.IsTwoSided] {a b : R} :
    I.bourneCon a b ↔ a - b ∈ I := by
  rw [bourneCon_rel_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    have hab : a - b = v - u := by
      calc a - b
          = (a + u) - (b + u) := (add_sub_add_right_eq_sub a b u).symm
        _ = (b + v) - (b + u) := by rw [h]
        _ = v - u := add_sub_add_left_eq_sub v u b
    rw [hab]
    exact I.sub_mem hv hu
  · intro hab
    exact ⟨0, I.zero_mem, a - b, hab, by rw [add_zero, add_sub_cancel]⟩

end BourneConRing

end Ideal

/-! ### Bourne-regular (`k`-regular) semiring homomorphisms -/

namespace RingHom

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- A semiring homomorphism `f : R →+* S` is Bourne-regular (`k`-regular) if `f a = f b` implies
that `a` and `b` are related by the Bourne congruence of `RingHom.ker f`. -/
class IsBourneRegular (f : R →+* S) : Prop where
  /-- Equal images under `f` imply Bourne congruence modulo `RingHom.ker f`. -/
  bourneCon_of_map_eq {a b : R} : f a = f b → (RingHom.ker f).bourneCon a b

/-- Characterization of Bourne-regular semiring homomorphisms. -/
@[simp, grind =]
theorem isBourneRegular_iff {f : R →+* S} :
    f.IsBourneRegular ↔ ∀ ⦃a b : R⦄, f a = f b → (RingHom.ker f).bourneCon a b :=
  ⟨fun h _ _ hab ↦ h.bourneCon_of_map_eq hab, fun h ↦ ⟨fun hab ↦ h hab⟩⟩

/-- Any semiring homomorphism `f : R →+* S` vanishing on a two-sided ideal `I` sends
`I.bourneCon`-congruent elements to equal elements in `S`. -/
theorem map_eq_of_bourneCon {I : Ideal R} [I.IsTwoSided] {f : R →+* S} (hf : I ≤ RingHom.ker f)
    {a b : R} (hab : I.bourneCon a b) : f a = f b := by
  obtain ⟨u, hu, v, hv, h⟩ := hab
  have hfu : f u = 0 := RingHom.mem_ker.mp (hf hu)
  have hfv : f v = 0 := RingHom.mem_ker.mp (hf hv)
  calc f a
      = f a + 0 := (add_zero (f a)).symm
    _ = f a + f u := by rw [hfu]
    _ = f (a + u) := (map_add f a u).symm
    _ = f (b + v) := by rw [h]
    _ = f b + f v := map_add f b v
    _ = f b + 0 := by rw [hfv]
    _ = f b := add_zero (f b)

/-- For a Bourne-regular homomorphism `f`, `f a = f b` holds if and only if `a` and `b` are Bourne
congruent modulo `RingHom.ker f`. -/
theorem map_eq_iff_bourneCon {f : R →+* S} [f.IsBourneRegular] {a b : R} :
    f a = f b ↔ (RingHom.ker f).bourneCon a b :=
  ⟨IsBourneRegular.bourneCon_of_map_eq, map_eq_of_bourneCon le_rfl⟩

/-- Every injective semiring homomorphism is Bourne-regular. -/
theorem IsBourneRegular.of_injective {f : R →+* S} (hf : Function.Injective f) :
    f.IsBourneRegular where
  bourneCon_of_map_eq hab := hf hab ▸ (RingHom.ker f).bourneCon.refl _

/-- The identity homomorphism on any semiring is Bourne-regular. -/
instance instIsBourneRegularId : (RingHom.id R).IsBourneRegular :=
  IsBourneRegular.of_injective fun _ _ h ↦ h

end Semiring

section Ring

variable {R S : Type*} [Ring R] [Semiring S]

/-- Every homomorphism out of a ring is Bourne-regular. -/
instance instIsBourneRegularOfRing (f : R →+* S) : f.IsBourneRegular where
  bourneCon_of_map_eq {a b} hab := by
    rw [Ideal.bourneCon_iff_sub_mem, RingHom.mem_ker, sub_eq_add_neg, map_add, hab,
      ← map_add, add_neg_cancel, map_zero]

end Ring

section Witnesses

/-- The canonical cast homomorphism `ℕ →+* Ideal ℕ` into the additively idempotent semiring of
ideals of `ℕ` has trivial kernel. -/
theorem ker_natCastRingHom_ideal_eq_bot :
    RingHom.ker (Nat.castRingHom (Ideal ℕ)) = ⊥ := by
  ext n
  simp only [RingHom.mem_ker, Nat.coe_castRingHom, Submodule.mem_bot]
  constructor
  · rcases n with _ | m
    · intro _; rfl
    · intro hm
      have hmem : (1 : ℕ) ∈ ((m + 1 : ℕ) : Ideal ℕ) := by
        rw [Nat.cast_succ, Submodule.add_eq_sup, Ideal.one_eq_top]
        exact Submodule.mem_sup_right trivial
      rw [hm, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
      omega
  · rintro rfl
    exact Nat.cast_zero

/-- The canonical cast homomorphism `ℕ →+* Ideal ℕ` is not Bourne-regular: `1` and `2` map to the
same element `⊤`, whereas `RingHom.ker (Nat.castRingHom (Ideal ℕ)) = ⊥`. -/
theorem not_isBourneRegular_natCastRingHom_ideal :
    ¬ (Nat.castRingHom (Ideal ℕ)).IsBourneRegular := by
  intro h
  have h12 : Nat.castRingHom (Ideal ℕ) 1 = Nat.castRingHom (Ideal ℕ) 2 := by
    change ((1 : ℕ) : Ideal ℕ) = ((1 + 1 : ℕ) : Ideal ℕ)
    rw [Nat.cast_add, Nat.cast_one, Submodule.add_eq_sup, sup_idem]
  have hcon := h.bourneCon_of_map_eq h12
  rw [Ideal.bourneCon_rel_iff, ker_natCastRingHom_ideal_eq_bot] at hcon
  obtain ⟨u, hu, v, hv, huv⟩ := hcon
  rw [Submodule.mem_bot] at hu hv
  omega

/-- Non-vacuity witness: there exists a Bourne-regular homomorphism between nontrivial semirings. -/
theorem exists_isBourneRegular_nat : ∃ f : ℕ →+* ℕ, f.IsBourneRegular :=
  ⟨RingHom.id ℕ, inferInstance⟩

/-- Non-tautology witness: there exists a semiring homomorphism between nontrivial commutative
semirings (`ℕ` and `Ideal ℕ`) that is not Bourne-regular. -/
theorem exists_not_isBourneRegular_nat : ∃ f : ℕ →+* Ideal ℕ, ¬ f.IsBourneRegular :=
  ⟨Nat.castRingHom (Ideal ℕ), not_isBourneRegular_natCastRingHom_ideal⟩

end Witnesses

end RingHom

/-! ### Projection, universal property, and First Isomorphism Theorem for `BourneQuotient` -/

namespace Ideal.BourneQuotient

section Mk

variable {R : Type*} [Semiring R]

/-- The canonical surjective semiring projection `R →+* I.BourneQuotient`. -/
def mk (I : Ideal R) [I.IsTwoSided] : R →+* I.BourneQuotient :=
  I.bourneCon.mk'

/-- Definitional unfolding of `Ideal.BourneQuotient.mk` as `I.bourneCon.mk'`. -/
theorem mk_def (I : Ideal R) [I.IsTwoSided] :
    mk I = I.bourneCon.mk' :=
  (rfl)

/-- The canonical projection `Ideal.BourneQuotient.mk I` is surjective. -/
theorem mk_surjective {I : Ideal R} [I.IsTwoSided] :
    Function.Surjective (mk I) :=
  I.bourneCon.mk'_surjective

/-- `RingHomSurjective` instance for `Ideal.BourneQuotient.mk I`. -/
instance instRingHomSurjectiveMk (I : Ideal R) [I.IsTwoSided] :
    RingHomSurjective (mk I) :=
  ⟨mk_surjective⟩

/-- Two elements have equal images in `I.BourneQuotient` if and only if they are related by
`I.bourneCon`. -/
theorem mk_eq_mk_iff {I : Ideal R} [I.IsTwoSided] {a b : R} :
    mk I a = mk I b ↔ I.bourneCon a b :=
  I.bourneCon.eq

/-- The kernel of `Ideal.BourneQuotient.mk I` equals the subtractive closure of `I`. -/
@[simp]
theorem ker_mk {I : Ideal R} [I.IsTwoSided] :
    RingHom.ker (mk I) = I.subtractiveClosure := by
  ext x
  rw [RingHom.mem_ker, ← map_zero (mk I), mk_eq_mk_iff, bourneCon_rel_iff,
    mem_subtractiveClosure_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    exact ⟨u, hu, by rwa [h, zero_add]⟩
  · rintro ⟨u, hu, hxu⟩
    exact ⟨u, hu, x + u, hxu, (zero_add (x + u)).symm⟩

/-- An element maps to `0` in `I.BourneQuotient` iff it belongs to `I.subtractiveClosure`. -/
theorem mk_eq_zero_iff {I : Ideal R} [I.IsTwoSided] {a : R} :
    mk I a = 0 ↔ a ∈ I.subtractiveClosure := by
  rw [← RingHom.mem_ker, ker_mk]

/-- Every two-sided ideal `I` is contained in the kernel of `Ideal.BourneQuotient.mk I`. -/
theorem le_ker_mk {I : Ideal R} [I.IsTwoSided] :
    I ≤ RingHom.ker (mk I) := by
  rw [ker_mk]
  exact le_subtractiveClosure

/-- The kernel of `Ideal.BourneQuotient.mk I` equals `I` if and only if `I` is subtractive. -/
theorem ker_mk_eq_self_iff {I : Ideal R} [I.IsTwoSided] :
    RingHom.ker (mk I) = I ↔ I.IsSubtractive := by
  rw [ker_mk, subtractiveClosure_eq_self_iff]

/-- The canonical projection `Ideal.BourneQuotient.mk I` is Bourne-regular. -/
instance instIsBourneRegularMk (I : Ideal R) [I.IsTwoSided] :
    (mk I).IsBourneRegular where
  bourneCon_of_map_eq hab := bourneCon_mono le_ker_mk (mk_eq_mk_iff.mp hab)

end Mk

section LiftAndIso

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Two semiring homomorphisms out of `I.BourneQuotient` are equal if their compositions with
`Ideal.BourneQuotient.mk I` are equal. -/
@[ext 1100]
theorem ringHom_ext {I : Ideal R} [I.IsTwoSided] ⦃f g : I.BourneQuotient →+* S⦄
    (h : f.comp (mk I) = g.comp (mk I)) : f = g :=
  RingHom.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := mk_surjective x
    exact RingHom.congr_fun h r

/-- Universal property of the Bourne quotient: a semiring homomorphism `f : R →+* S` vanishing on a
two-sided ideal `I` (`I ≤ RingHom.ker f`) descends to `I.BourneQuotient →+* S`. -/
def lift (I : Ideal R) [I.IsTwoSided] (f : R →+* S) (hf : I ≤ RingHom.ker f) :
    I.BourneQuotient →+* S where
  toFun x := Quotient.liftOn' x f fun _ _ hab ↦ RingHom.map_eq_of_bourneCon hf hab
  map_zero' := map_zero f
  map_one' := map_one f
  map_add' x y := Quotient.inductionOn₂ x y (map_add f)
  map_mul' x y := Quotient.inductionOn₂ x y (map_mul f)

/-- Evaluating `Ideal.BourneQuotient.lift` on `mk I r` recovers `f r`. -/
@[simp, grind =]
theorem lift_mk {I : Ideal R} [I.IsTwoSided] (f : R →+* S) (hf : I ≤ RingHom.ker f) (r : R) :
    lift I f hf (mk I r) = f r :=
  (rfl)

/-- Composing `Ideal.BourneQuotient.lift I f hf` with `mk I` recovers `f`. -/
@[simp]
theorem lift_comp_mk {I : Ideal R} [I.IsTwoSided] (f : R →+* S) (hf : I ≤ RingHom.ker f) :
    (lift I f hf).comp (mk I) = f :=
  (rfl)

/-- Uniqueness of the descended homomorphism out of `I.BourneQuotient`. -/
theorem lift_unique {I : Ideal R} [I.IsTwoSided] {f : R →+* S} (hf : I ≤ RingHom.ker f)
    {g : I.BourneQuotient →+* S} (hg : g.comp (mk I) = f) :
    g = lift I f hf :=
  ringHom_ext (hg.trans (lift_comp_mk f hf).symm)

/-- Existence and uniqueness of the descended semiring homomorphism out of `I.BourneQuotient`. -/
theorem existsUnique_lift (I : Ideal R) [I.IsTwoSided] (f : R →+* S) (hf : I ≤ RingHom.ker f) :
    ∃! g : I.BourneQuotient →+* S, g.comp (mk I) = f :=
  ⟨lift I f hf, lift_comp_mk f hf, fun _ hg ↦ lift_unique hf hg⟩

/-- Functoriality of `Ideal.BourneQuotient`: a semiring homomorphism `f : R →+* S` sending `I` into
`J` (`I ≤ J.comap f`) induces `I.BourneQuotient →+* J.BourneQuotient`. -/
def map (I : Ideal R) (J : Ideal S) [I.IsTwoSided] [J.IsTwoSided] (f : R →+* S)
    (hf : I ≤ J.comap f) : I.BourneQuotient →+* J.BourneQuotient :=
  lift I ((mk J).comp f) fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, mk_eq_zero_iff]
    exact le_subtractiveClosure (hf hx)

/-- Evaluating `Ideal.BourneQuotient.map` on `mk I r` gives `mk J (f r)`. -/
@[simp, grind =]
theorem map_mk {I : Ideal R} {J : Ideal S} [I.IsTwoSided] [J.IsTwoSided] {f : R →+* S}
    (hf : I ≤ J.comap f) (r : R) :
    map I J f hf (mk I r) = mk J (f r) :=
  (rfl)

/-- `Ideal.BourneQuotient.map` sends the identity homomorphism to the identity homomorphism. -/
@[simp]
theorem map_id (I : Ideal R) [I.IsTwoSided] :
    map I I (RingHom.id R) (Ideal.comap_id I).ge = RingHom.id I.BourneQuotient := by
  ext x
  simp

/-- `Ideal.BourneQuotient.map` respects composition of semiring homomorphisms. -/
theorem map_comp {T : Type*} [Semiring T] {I : Ideal R} {J : Ideal S} {K : Ideal T}
    [I.IsTwoSided] [J.IsTwoSided] [K.IsTwoSided] {f : R →+* S} {g : S →+* T}
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    (map J K g hg).comp (map I J f hf) = map I K (g.comp f) (hf.trans (Ideal.comap_mono hg)) := by
  ext x
  simp

/-- Canonical computable semiring isomorphism between `I.BourneQuotient` and
`I.subtractiveClosure.BourneQuotient`. -/
def equivSubtractiveClosure (I : Ideal R) [I.IsTwoSided] :
    I.BourneQuotient ≃+* I.subtractiveClosure.BourneQuotient where
  __ := lift I (mk I.subtractiveClosure) (le_subtractiveClosure.trans le_ker_mk)
  invFun := lift I.subtractiveClosure (mk I) (by rw [ker_mk])
  left_inv x := by obtain ⟨r, rfl⟩ := mk_surjective x; rfl
  right_inv x := by obtain ⟨r, rfl⟩ := mk_surjective x; rfl

/-- Forward evaluation of `Ideal.BourneQuotient.equivSubtractiveClosure` on `mk I r`. -/
@[simp, grind =]
theorem equivSubtractiveClosure_mk {I : Ideal R} [I.IsTwoSided] (r : R) :
    equivSubtractiveClosure I (mk I r) = mk I.subtractiveClosure r :=
  (rfl)

/-- Inverse evaluation of `Ideal.BourneQuotient.equivSubtractiveClosure` on
`mk I.subtractiveClosure r`. -/
@[simp, grind =]
theorem equivSubtractiveClosure_symm_mk {I : Ideal R} [I.IsTwoSided] (r : R) :
    (equivSubtractiveClosure I).symm (mk I.subtractiveClosure r) = mk I r :=
  (rfl)

/-- If `f : R →+* S` is surjective, then `Ideal.BourneQuotient.lift I f hf` is surjective. -/
theorem lift_surjective_of_surjective {I : Ideal R} [I.IsTwoSided] {f : R →+* S}
    (hf : I ≤ RingHom.ker f) (hsurj : Function.Surjective f) :
    Function.Surjective (lift I f hf) := by
  intro s
  obtain ⟨r, rfl⟩ := hsurj s
  exact ⟨mk I r, rfl⟩

/-- When `f : R →+* S` is Bourne-regular, the descended map `(RingHom.ker f).BourneQuotient →+* S`
is injective. -/
theorem lift_ker_injective {f : R →+* S} [f.IsBourneRegular] :
    Function.Injective (lift (RingHom.ker f) f le_rfl) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  exact mk_eq_mk_iff.mpr (RingHom.IsBourneRegular.bourneCon_of_map_eq hxy)

/-- **Bourne's First Isomorphism Theorem**: a surjective Bourne-regular semiring homomorphism
`f : R →+* S` induces a canonical semiring isomorphism `(RingHom.ker f).BourneQuotient ≃+* S`. -/
noncomputable def quotientKerEquivOfSurjective (f : R →+* S) [f.IsBourneRegular]
    (hf : Function.Surjective f) : (RingHom.ker f).BourneQuotient ≃+* S :=
  RingEquiv.ofBijective (lift (RingHom.ker f) f le_rfl)
    ⟨lift_ker_injective, lift_surjective_of_surjective le_rfl hf⟩

/-- Underlying map of `Ideal.BourneQuotient.quotientKerEquivOfSurjective`. -/
theorem quotientKerEquivOfSurjective_apply (f : R →+* S) [f.IsBourneRegular]
    (hf : Function.Surjective f) (x : (RingHom.ker f).BourneQuotient) :
    quotientKerEquivOfSurjective f hf x = lift (RingHom.ker f) f le_rfl x :=
  (rfl)

/-- Evaluating `quotientKerEquivOfSurjective f hf` on `mk (RingHom.ker f) r` gives `f r`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_mk {f : R →+* S} [f.IsBourneRegular]
    (hf : Function.Surjective f) (r : R) :
    quotientKerEquivOfSurjective f hf (mk (RingHom.ker f) r) = f r :=
  (rfl)

/-- Evaluating the inverse of `quotientKerEquivOfSurjective f hf` on `f r` gives
`mk (RingHom.ker f) r`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_symm_apply {f : R →+* S} [f.IsBourneRegular]
    (hf : Function.Surjective f) (r : R) :
    (quotientKerEquivOfSurjective f hf).symm (f r) = mk (RingHom.ker f) r := by
  apply (quotientKerEquivOfSurjective f hf).injective
  simp

end LiftAndIso

end Ideal.BourneQuotient

end
