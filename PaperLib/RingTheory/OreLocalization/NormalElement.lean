module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Data.ZMod.Basic

/-!
# Prime and Semiprime Ring Invariance, Normal Elements, and Height-One Prime Ideals

Building on `IsPrimeRing`, `IsSemiprimeRing`, `TwoSidedIdeal.IsPrime`, and
`TwoSidedIdeal.IsCompletelyPrime` (and their commutative and quotient characterizations) imported
from `PaperLib.RingTheory.TwoSidedIdeal.Prime`, this module develops:

- Opposite-ring, ring-equivalence, and commutative-domain characterizations of `IsPrimeRing` and
  `IsSemiprimeRing`, together with concrete commutative and noncommutative witnesses over `ℤ`,
  `ZMod 4`, and `Matrix (Fin 2) (Fin 2) ℤ`.
- Normal elements in multiplicative types and associative rings (`Ring.IsNormalElement`), closure
  under `0`, `1`, `*`, and `Submonoid.closure`, and concrete normal/non-normal matrix witnesses.
- Height-one prime two-sided ideals (`TwoSidedIdeal.IsHeightOnePrime`) and their prime-ring
  characterization, principal two-sided ideal membership for normal elements, normal prime
  avoidance on `Submonoid.closure`, and concrete prime and height-one prime witnesses over `ℤ`,
  `ZMod 4`, and `Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

- `IsPrimeRing.eq_zero_or_eq_zero`, `IsSemiprimeRing.eq_zero_of_forall_mul_self`,
  `IsPrimeRing.instIsPrimeRingOfIsDomain`, `isPrimeRing_of_isDomain`, `isSemiprimeRing_of_isDomain`,
  `isPrimeRing_iff_isDomain`, `isPrimeRing_mulOpposite_iff`, `isSemiprimeRing_mulOpposite_iff`,
  `RingEquiv.isPrimeRing_iff`, `RingEquiv.isSemiprimeRing_iff`, `isPrimeRing_matrix_int`,
  `not_isPrimeRing_zmod_four`, and `not_isSemiprimeRing_zmod_four`: supplementary API and witnesses
  for `IsPrimeRing` and `IsSemiprimeRing` (defined in `PaperLib.RingTheory.TwoSidedIdeal.Prime`).
- `Ring.IsNormalElement`: an element $z \in R$ satisfying $z R = R z$, with closure under `0`, `1`,
  `*`, and `Submonoid.closure`, scalar matrix witness `Ring.isNormalElement_two_smul_one_matrix`,
  and non-normal projection witness `Ring.not_isNormalElement_inl_comp_fst`.
- `TwoSidedIdeal.IsHeightOnePrime`: height-one prime two-sided ideals in associative rings, with
  `TwoSidedIdeal.mem_span_singleton_iff_exists_mul_right`, `TwoSidedIdeal.asIdeal_eq_top_iff`,
  `TwoSidedIdeal.ringCon_mk'_eq_zero_iff`, and
  `TwoSidedIdeal.noZeroDivisors_quotient_of_isCompletelyPrime`.
- `TwoSidedIdeal.mem_or_mem_of_isNormalElement_of_mul_mem`,
  `TwoSidedIdeal.exists_mem_of_mem_submonoid_closure_of_isPrime`: normal prime avoidance on
  `Submonoid.closure`.
- `TwoSidedIdeal.isHeightOnePrime_iff_of_isPrimeRing`,
  `TwoSidedIdeal.isPrime_span_two_smul_one_matrix`,
  `TwoSidedIdeal.not_isCompletelyPrime_span_two_smul_one_matrix`,
  `TwoSidedIdeal.isHeightOnePrime_span_natPrime`,
  `TwoSidedIdeal.not_isHeightOnePrime_span_two_zmod4`: prime-ring characterization and concrete
  witnesses over `Matrix (Fin 2) (Fin 2) ℤ`, `ℤ`, and `ZMod 4`.
-/

@[expose] public section

section PrimeAndSemiprimeRings

section RingAPI

variable {R S : Type*} [Ring R] [Ring S]

/-- In a prime ring $R$, if $a r b = 0$ for every $r \in R$, then $a = 0$ or $b = 0$. -/
theorem IsPrimeRing.eq_zero_or_eq_zero (h : IsPrimeRing R) {a b : R}
    (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 :=
  (isPrimeRing_iff_forall_mul_mul_eq_zero.mp h).2 a b hab

/-- In a semiprime ring $R$, if $a r a = 0$ for every $r \in R$, then $a = 0$. -/
theorem IsSemiprimeRing.eq_zero_of_forall_mul_self (h : IsSemiprimeRing R) {a : R}
    (ha : ∀ r : R, a * r * a = 0) : a = 0 :=
  isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp h a ha

namespace IsPrimeRing

/-- Every domain is a prime ring. -/
instance instIsPrimeRingOfIsDomain [IsDomain R] : IsPrimeRing R :=
  isPrimeRing_iff_forall_mul_mul_eq_zero.mpr ⟨inferInstance, fun _ _ hab ↦ by simpa using hab 1⟩

end IsPrimeRing

/-- Explicit theorem wrapper that every domain is a prime ring. -/
theorem isPrimeRing_of_isDomain [IsDomain R] : IsPrimeRing R :=
  inferInstance

/-- Explicit theorem wrapper that every domain is a semiprime ring. -/
theorem isSemiprimeRing_of_isDomain [IsDomain R] : IsSemiprimeRing R :=
  inferInstance

/-- The opposite ring $R^{\mathrm{op}}$ is prime if and only if $R$ is prime. -/
@[simp]
theorem isPrimeRing_mulOpposite_iff : IsPrimeRing Rᵐᵒᵖ ↔ IsPrimeRing R := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero, isPrimeRing_iff_forall_mul_mul_eq_zero,
    MulOpposite.opEquiv.symm.nontrivial_congr]
  refine and_congr_right' ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · rcases h (MulOpposite.op b) (MulOpposite.op a)
      (fun r ↦ MulOpposite.unop_injective (by simp [mul_assoc, hab r.unop])) with hb | ha
    · exact Or.inr (MulOpposite.op_injective hb)
    · exact Or.inl (MulOpposite.op_injective ha)
  · rcases h b.unop a.unop
      (fun r ↦ MulOpposite.op_injective (by simp [← mul_assoc, hab (MulOpposite.op r)]))
      with hb | ha
    · exact Or.inr (MulOpposite.unop_injective hb)
    · exact Or.inl (MulOpposite.unop_injective ha)

/-- The opposite ring $R^{\mathrm{op}}$ is semiprime if and only if $R$ is semiprime. -/
@[simp]
theorem isSemiprimeRing_mulOpposite_iff : IsSemiprimeRing Rᵐᵒᵖ ↔ IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero, isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · exact MulOpposite.op_injective
      (h (MulOpposite.op a) fun r ↦ MulOpposite.unop_injective (by simp [mul_assoc, ha r.unop]))
  · exact MulOpposite.unop_injective
      (h a.unop fun r ↦ MulOpposite.op_injective (by simp [← mul_assoc, ha (MulOpposite.op r)]))

/-- Transport of `IsPrimeRing` along a ring isomorphism $R \simeq+* S$. -/
theorem RingEquiv.isPrimeRing (e : R ≃+* S) (hR : IsPrimeRing R) : IsPrimeRing S := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hR ⊢
  rcases hR with ⟨_, hP⟩
  refine ⟨e.symm.nontrivial, fun a b hab ↦ ?_⟩
  rcases hP (e.symm a) (e.symm b) (fun r ↦ e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, hab (e r), map_zero]))
    with ha | hb
  · exact Or.inl (e.symm.injective (ha.trans (map_zero e.symm).symm))
  · exact Or.inr (e.symm.injective (hb.trans (map_zero e.symm).symm))

/-- Ring-equivalence invariance of `IsPrimeRing`. -/
theorem RingEquiv.isPrimeRing_iff (e : R ≃+* S) : IsPrimeRing R ↔ IsPrimeRing S :=
  ⟨e.isPrimeRing, e.symm.isPrimeRing⟩

/-- Transport of `IsSemiprimeRing` along a ring isomorphism $R \simeq+* S$. -/
theorem RingEquiv.isSemiprimeRing (e : R ≃+* S) (hR : IsSemiprimeRing R) : IsSemiprimeRing S := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hR ⊢
  intro a ha
  have h0 : e.symm a = 0 := hR (e.symm a) fun r ↦ e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply, ha (e r), map_zero])
  exact e.symm.injective (h0.trans (map_zero e.symm).symm)

/-- Ring-equivalence invariance of `IsSemiprimeRing`. -/
theorem RingEquiv.isSemiprimeRing_iff (e : R ≃+* S) : IsSemiprimeRing R ↔ IsSemiprimeRing S :=
  ⟨e.isSemiprimeRing, e.symm.isSemiprimeRing⟩

end RingAPI

section CommRingAPI

variable {A : Type*} [CommRing A]

/-- A commutative ring is prime if and only if it is a domain. -/
theorem isPrimeRing_iff_isDomain : IsPrimeRing A ↔ IsDomain A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  rcases isPrimeRing_iff_forall_mul_mul_eq_zero.mp h with ⟨_, hP⟩
  have : NoZeroDivisors A :=
    ⟨fun {a b} hab ↦ hP a b fun r ↦ by rw [mul_right_comm, hab, zero_mul]⟩
  exact NoZeroDivisors.to_isDomain A

end CommRingAPI

section PrimeRingWitnesses

/-- The ring of integers $\mathbb{Z}$ is a prime ring. -/
theorem isPrimeRing_int : IsPrimeRing ℤ :=
  inferInstance

/-- The ring of integers $\mathbb{Z}$ is a semiprime ring. -/
theorem isSemiprimeRing_int : IsSemiprimeRing ℤ :=
  inferInstance

/-- The noncommutative $2 \times 2$ integer matrix ring $M_2(\mathbb{Z})$ is a prime ring (that is
not a domain). -/
theorem isPrimeRing_matrix_int : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  matrix_isPrimeRing_iff.mpr inferInstance

/-- The noncommutative matrix ring $M_2(\mathbb{Z})$ is a semiprime ring. -/
theorem isSemiprimeRing_matrix_int : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  @IsPrimeRing.toIsSemiprimeRing _ _ isPrimeRing_matrix_int

/-- The nontrivial commutative ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is not semiprime because
$2 \cdot r \cdot 2 = 0$ for every $r \in \mathbb{Z}/4\mathbb{Z}$ while $2 \ne 0$. -/
theorem not_isSemiprimeRing_zmod_four : ¬ IsSemiprimeRing (ZMod 4) := by
  intro h
  have h2 : (2 : ZMod 4) = 0 := h.eq_zero_of_forall_mul_self (a := 2) (by decide)
  exact absurd h2 (by decide)

/-- The nontrivial commutative ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is not a prime ring. -/
theorem not_isPrimeRing_zmod_four : ¬ IsPrimeRing (ZMod 4) :=
  fun h ↦ not_isSemiprimeRing_zmod_four (@IsPrimeRing.toIsSemiprimeRing _ _ h)

/-- Positive non-vacuity witness for `IsPrimeRing` on a noncommutative nontrivial ring. -/
theorem exists_isPrimeRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsPrimeRing R :=
  ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, isPrimeRing_matrix_int⟩

/-- Negative non-tautology witness for `IsPrimeRing` on a nontrivial ring (`ZMod 4`). -/
theorem exists_not_isPrimeRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsPrimeRing R :=
  ⟨ZMod 4, inferInstance, ZMod.nontrivial_iff.mpr (by decide), not_isPrimeRing_zmod_four⟩

/-- Positive non-vacuity witness for `IsSemiprimeRing` on a noncommutative nontrivial ring. -/
theorem exists_isSemiprimeRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsSemiprimeRing R :=
  ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, isSemiprimeRing_matrix_int⟩

/-- Negative non-tautology witness for `IsSemiprimeRing` on a nontrivial ring (`ZMod 4`). -/
theorem exists_not_isSemiprimeRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsSemiprimeRing R :=
  ⟨ZMod 4, inferInstance, ZMod.nontrivial_iff.mpr (by decide), not_isSemiprimeRing_zmod_four⟩

end PrimeRingWitnesses

end PrimeAndSemiprimeRings

section NormalElements

namespace Ring

variable {R : Type*}

/-- An element $z$ of a type $R$ with multiplication is a *normal element* if $z R = R z$, that is,
for every $a \in R$ there exist $b, c \in R$ such that $z a = b z$ and $a z = z c$. -/
def IsNormalElement [Mul R] (z : R) : Prop :=
  (∀ a : R, ∃ b : R, z * a = b * z) ∧ (∀ a : R, ∃ c : R, a * z = z * c)

/-- Definitional unfolding of `Ring.IsNormalElement`. -/
lemma isNormalElement_def [Mul R] (z : R) :
    IsNormalElement z = ((∀ a : R, ∃ b : R, z * a = b * z) ∧ (∀ a : R, ∃ c : R, a * z = z * c)) :=
  rfl

/-- Characterization of `Ring.IsNormalElement`. -/
@[grind =]
lemma isNormalElement_iff [Mul R] {z : R} :
    IsNormalElement z ↔ (∀ a : R, ∃ b : R, z * a = b * z) ∧ (∀ a : R, ∃ c : R, a * z = z * c) :=
  Iff.rfl

/-- In any commutative magma, every element satisfies `Ring.IsNormalElement`. -/
lemma isNormalElement_of_commMagma [CommMagma R] (z : R) : IsNormalElement z :=
  ⟨fun a ↦ ⟨a, mul_comm z a⟩, fun a ↦ ⟨a, mul_comm a z⟩⟩

/-- In any multiplicative type with an absorbing zero, $0$ satisfies `Ring.IsNormalElement`. -/
lemma IsNormalElement.zero [MulZeroClass R] : IsNormalElement (0 : R) :=
  ⟨fun _ ↦ ⟨0, by rw [zero_mul, zero_mul]⟩, fun _ ↦ ⟨0, by rw [mul_zero, zero_mul]⟩⟩

/-- In any monoid, the multiplicative identity $1$ satisfies `Ring.IsNormalElement`. -/
lemma IsNormalElement.one [Monoid R] : IsNormalElement (1 : R) :=
  ⟨fun a ↦ ⟨a, by rw [one_mul, mul_one]⟩, fun a ↦ ⟨a, by rw [mul_one, one_mul]⟩⟩

/-- In any semigroup, the product of two normal elements is normal. -/
lemma IsNormalElement.mul [Semigroup R] {z w : R}
    (hz : IsNormalElement z) (hw : IsNormalElement w) :
    IsNormalElement (z * w) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨b₁, hb₁⟩ := hw.1 a
    obtain ⟨b₂, hb₂⟩ := hz.1 b₁
    exact ⟨b₂, by rw [mul_assoc, hb₁, ← mul_assoc, hb₂, mul_assoc]⟩
  · obtain ⟨c₁, hc₁⟩ := hz.2 a
    obtain ⟨c₂, hc₂⟩ := hw.2 c₁
    exact ⟨c₂, by rw [← mul_assoc, hc₁, mul_assoc, hc₂, ← mul_assoc]⟩

/-- In any monoid $R$, every element of `Submonoid.closure` of a set $T$ of normal elements
satisfies `Ring.IsNormalElement`. -/
lemma isNormalElement_of_mem_submonoid_closure [Monoid R] {T : Set R}
    (hT : ∀ z ∈ T, IsNormalElement z) {s : R} (hs : s ∈ Submonoid.closure T) :
    IsNormalElement s :=
  Submonoid.closure_induction hT IsNormalElement.one (fun _ _ _ _ ↦ IsNormalElement.mul) hs

end Ring

end NormalElements

section NormalElementWitnesses

namespace Ring

/-- In $M_2(\mathbb{Z})$, the scalar matrix $2 \cdot I_2$ is nonzero. -/
lemma two_smul_one_matrix_ne_zero : (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ≠ 0 := by
  intro h
  have h00 := congr_fun₂ h 0 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at h00
  omega

/-- In $M_2(\mathbb{Z})$, the scalar matrix $2 \cdot I_2$ is distinct from the identity matrix
$I_2$. -/
lemma two_smul_one_matrix_ne_one : (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ≠ 1 := by
  intro h
  have h00 := congr_fun₂ h 0 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h00
  omega

/-- In the noncommutative matrix ring $M_2(\mathbb{Z})$, the scalar matrix $2 \cdot I_2$ satisfies
`Ring.IsNormalElement`. -/
lemma isNormalElement_two_smul_one_matrix :
    IsNormalElement (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :=
  ⟨fun A ↦ ⟨A, by rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]⟩,
    fun A ↦ ⟨A, by rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]⟩⟩

/-- Over the noncommutative matrix ring $M_2(\mathbb{Z})$, there exists a nonzero, non-identity
normal element, witnessed by $2 \cdot I_2$. -/
lemma exists_isNormalElement :
    ∃ x : Matrix (Fin 2) (Fin 2) ℤ, x ≠ 0 ∧ x ≠ 1 ∧ IsNormalElement x :=
  ⟨2 • 1, two_smul_one_matrix_ne_zero, two_smul_one_matrix_ne_one,
    isNormalElement_two_smul_one_matrix⟩

/-- In the endomorphism ring of $\mathbb{Z} \times \mathbb{Z}$, the first-coordinate projection
$p(x, y) = (x, 0)$ given by `(LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)` does not satisfy
`Ring.IsNormalElement`. -/
lemma not_isNormalElement_inl_comp_fst :
    ¬ IsNormalElement ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)) := by
  intro hp
  let s : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
  obtain ⟨b, hb⟩ := hp.1 s
  have h01 := congr_arg (fun g : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) ↦ (g (0, 1)).1) hb
  simp only [mul_apply_eq_comp, s, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.inl_apply, map_zero, Prod.fst_zero, one_ne_zero] at h01

/-- Over the nontrivial endomorphism ring of $\mathbb{Z} \times \mathbb{Z}$, there exists an
endomorphism that does not satisfy `Ring.IsNormalElement`. -/
lemma exists_not_isNormalElement :
    ∃ f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ), ¬ IsNormalElement f :=
  ⟨(LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ), not_isNormalElement_inl_comp_fst⟩

end Ring

end NormalElementWitnesses

section PrimeTwoSidedIdeals

namespace TwoSidedIdeal

variable {R : Type*} [Ring R]

/-- Every element $z$ belongs to the principal two-sided ideal $(z)$ (`TwoSidedIdeal.span`) that
it generates. -/
lemma mem_span_singleton_self (z : R) : z ∈ span {z} :=
  subset_span rfl

/-- If $z$ is a normal element of a ring $R$, then the principal two-sided ideal $(z)$ coincides
with the right ideal $z R$. -/
lemma mem_span_singleton_iff_exists_mul_right {z : R} (hz : Ring.IsNormalElement z) (x : R) :
    x ∈ span {z} ↔ ∃ a : R, x = z * a := by
  constructor
  · intro hx
    let J : TwoSidedIdeal R := mk' {y : R | ∃ a : R, y = z * a}
      ⟨0, (mul_zero z).symm⟩
      (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (mul_add z a b).symm⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨-a, (mul_neg z a).symm⟩)
      (by
        rintro r _ ⟨a, rfl⟩
        obtain ⟨c, hc⟩ := hz.2 r
        exact ⟨c * a, by rw [← _root_.mul_assoc, hc, _root_.mul_assoc]⟩)
      (by rintro _ r ⟨a, rfl⟩; exact ⟨a * r, _root_.mul_assoc z a r⟩)
    have hle : span {z} ≤ J := span_le.mpr (Set.singleton_subset_iff.mpr
      ((mem_mk' _ _ _ _ _ _ z).mpr ⟨1, (mul_one z).symm⟩))
    exact (mem_mk' _ _ _ _ _ _ x).mp (hle hx)
  · rintro ⟨a, rfl⟩
    exact mul_mem_right (span {z}) z a (mem_span_singleton_self z)

/-- The principal two-sided ideal $(z)$ (`TwoSidedIdeal.span`) is nonzero if and only if
$z \ne 0$. -/
lemma span_singleton_ne_bot_iff {z : R} :
    span {z} ≠ ⊥ ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (by rw [eq_bot_iff, span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_bot])
  · intro hz h
    have hmem : z ∈ (⊥ : TwoSidedIdeal R) := h ▸ mem_span_singleton_self z
    rw [mem_bot] at hmem
    exact hz hmem

/-- A two-sided ideal $P$ of a ring $R$ is a *height-one prime ideal* if $P$ is prime, there exists
a prime two-sided ideal $Q_0 < P$, and there is no strictly ascending chain $Q_1 < Q_2 < P$ of
prime two-sided ideals. -/
def IsHeightOnePrime (P : TwoSidedIdeal R) : Prop :=
  P.IsPrime ∧ (∃ Q₀ : TwoSidedIdeal R, Q₀.IsPrime ∧ Q₀ < P) ∧
    ∀ Q₁ Q₂ : TwoSidedIdeal R, Q₁.IsPrime → Q₂.IsPrime → Q₁ < Q₂ → Q₂ < P → False

/-- Definitional unfolding of `TwoSidedIdeal.IsHeightOnePrime`. -/
lemma isHeightOnePrime_def (P : TwoSidedIdeal R) :
    P.IsHeightOnePrime =
      (P.IsPrime ∧ (∃ Q₀ : TwoSidedIdeal R, Q₀.IsPrime ∧ Q₀ < P) ∧
        ∀ Q₁ Q₂ : TwoSidedIdeal R, Q₁.IsPrime → Q₂.IsPrime → Q₁ < Q₂ → Q₂ < P → False) :=
  rfl

/-- Characterization of `TwoSidedIdeal.IsHeightOnePrime`. -/
@[grind =]
lemma isHeightOnePrime_iff {P : TwoSidedIdeal R} :
    P.IsHeightOnePrime ↔
      P.IsPrime ∧ (∃ Q₀ : TwoSidedIdeal R, Q₀.IsPrime ∧ Q₀ < P) ∧
        ∀ Q₁ Q₂ : TwoSidedIdeal R, Q₁.IsPrime → Q₂.IsPrime → Q₁ < Q₂ → Q₂ < P → False :=
  Iff.rfl

/-- Primality projection for `TwoSidedIdeal.IsHeightOnePrime`. -/
lemma IsHeightOnePrime.isPrime {P : TwoSidedIdeal R} (hP : P.IsHeightOnePrime) : P.IsPrime :=
  hP.1

/-- Existence of a strictly smaller prime two-sided ideal below a height-one prime ideal. -/
lemma IsHeightOnePrime.exists_lt_isPrime {P : TwoSidedIdeal R} (hP : P.IsHeightOnePrime) :
    ∃ Q₀ : TwoSidedIdeal R, Q₀.IsPrime ∧ Q₀ < P :=
  hP.2.1

/-- Nonzero projection for `TwoSidedIdeal.IsHeightOnePrime`. -/
lemma IsHeightOnePrime.ne_bot {P : TwoSidedIdeal R} (hP : P.IsHeightOnePrime) : P ≠ ⊥ := by
  obtain ⟨Q₀, -, hQ₀P⟩ := hP.exists_lt_isPrime
  intro hbot
  subst hbot
  exact lt_irrefl (⊥ : TwoSidedIdeal R) (lt_of_le_of_lt bot_le hQ₀P)

/-- No prime two-sided ideal lies strictly between two prime ideals below a height-one prime. -/
lemma IsHeightOnePrime.not_lt_lt {P Q₁ Q₂ : TwoSidedIdeal R} (hP : P.IsHeightOnePrime)
    (hQ₁ : Q₁.IsPrime) (hQ₂ : Q₂.IsPrime) (h12 : Q₁ < Q₂) (h2P : Q₂ < P) : False :=
  hP.2.2 Q₁ Q₂ hQ₁ hQ₂ h12 h2P

/-- In a prime ring $R$, the zero two-sided ideal $\bot$ is prime. -/
lemma isPrime_bot_of_isPrimeRing [hR : IsPrimeRing R] : (⊥ : TwoSidedIdeal R).IsPrime := by
  rcases isPrimeRing_iff_forall_mul_mul_eq_zero.mp hR with ⟨_, hP⟩
  refine isPrime_iff_forall_mul_mul_mem.mpr ⟨?_, fun a b hab ↦ ?_⟩
  · intro h
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ mem_top R
    rw [mem_bot] at h1
    exact one_ne_zero h1
  · have hab0 : ∀ r : R, a * r * b = 0 := fun r ↦ by
      have hr := hab r
      rw [mem_bot] at hr
      exact hr
    rcases hP a b hab0 with rfl | rfl
    · exact Or.inl (zero_mem _)
    · exact Or.inr (zero_mem _)

/-- Over a prime ring $R$, a two-sided ideal $P$ is a height-one prime ideal if and only if $P$ is
a nonzero prime two-sided ideal whose only strictly smaller prime two-sided ideal is $\bot$. -/
lemma isHeightOnePrime_iff_of_isPrimeRing [IsPrimeRing R] {P : TwoSidedIdeal R} :
    P.IsHeightOnePrime ↔
      P.IsPrime ∧ P ≠ ⊥ ∧ ∀ Q : TwoSidedIdeal R, Q.IsPrime → Q < P → Q = ⊥ := by
  have hbot : (⊥ : TwoSidedIdeal R).IsPrime := isPrime_bot_of_isPrimeRing
  constructor
  · intro hP
    refine ⟨hP.isPrime, hP.ne_bot, fun Q hQ hQP ↦ ?_⟩
    by_contra hQ_ne
    exact hP.not_lt_lt hbot hQ (bot_lt_iff_ne_bot.mpr hQ_ne) hQP
  · rintro ⟨hP, hP_ne, hmin⟩
    refine ⟨hP, ⟨⊥, hbot, bot_lt_iff_ne_bot.mpr hP_ne⟩, fun Q₁ Q₂ _ hQ₂ h12 h2P ↦ ?_⟩
    have hQ₂_bot : Q₂ = ⊥ := hmin Q₂ hQ₂ h2P
    subst hQ₂_bot
    exact lt_irrefl (⊥ : TwoSidedIdeal R) (lt_of_le_of_lt bot_le h12)

/-- Minimality among nonzero prime two-sided ideals for `TwoSidedIdeal.IsHeightOnePrime` over a
prime ring. -/
lemma IsHeightOnePrime.eq_of_le [IsPrimeRing R] {P Q : TwoSidedIdeal R} (hP : P.IsHeightOnePrime)
    (hQ : Q.IsPrime) (hQ_bot : Q ≠ ⊥) (hQP : Q ≤ P) : Q = P := by
  rcases eq_or_lt_of_le hQP with rfl | hlt
  · rfl
  · exact False.elim (hQ_bot ((isHeightOnePrime_iff_of_isPrimeRing.mp hP).2.2 Q hQ hlt))

/-- The zero two-sided ideal $\bot$ of a ring does not satisfy `TwoSidedIdeal.IsHeightOnePrime`. -/
lemma not_isHeightOnePrime_bot : ¬ (⊥ : TwoSidedIdeal R).IsHeightOnePrime :=
  fun h ↦ h.ne_bot rfl

/-- The unit two-sided ideal $\top$ of a ring does not satisfy `TwoSidedIdeal.IsHeightOnePrime`. -/
lemma not_isHeightOnePrime_top : ¬ (⊤ : TwoSidedIdeal R).IsHeightOnePrime :=
  fun h ↦ not_isPrime_top h.isPrime

/-- In any domain $R$, the zero two-sided ideal $\bot$ satisfies
`TwoSidedIdeal.IsCompletelyPrime`. -/
lemma isCompletelyPrime_bot [IsDomain R] : (⊥ : TwoSidedIdeal R).IsCompletelyPrime :=
  ⟨bot_ne_top, fun hab ↦ by simpa only [mem_bot] using mul_eq_zero.mp hab⟩

/-- In any domain $R$, the zero two-sided ideal $\bot$ satisfies `TwoSidedIdeal.IsPrime`. -/
lemma isPrime_bot [IsDomain R] : (⊥ : TwoSidedIdeal R).IsPrime :=
  isCompletelyPrime_bot.isPrime

/-- For a two-sided ideal $P$ of a ring $R$, the associated left ideal (`TwoSidedIdeal.asIdeal`)
equals $\top$ if and only if $P = \top$. -/
@[simp, grind =]
theorem asIdeal_eq_top_iff {P : TwoSidedIdeal R} : P.asIdeal = ⊤ ↔ P = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_asIdeal, one_mem_iff]

/-- For a two-sided ideal $P$ of a ring $R$, the quotient class of $x \in R$ modulo $P$ equals $0$
if and only if $x \in P$. -/
lemma ringCon_mk'_eq_zero_iff {P : TwoSidedIdeal R} {x : R} :
    P.ringCon.mk' x = 0 ↔ x ∈ P := by
  rw [← mem_ker, ker_ringCon_mk']

/-- If $P$ is a completely prime two-sided ideal of a ring $R$, then the quotient ring $R / P$ has
no nonzero zero divisors. -/
lemma noZeroDivisors_quotient_of_isCompletelyPrime {P : TwoSidedIdeal R}
    (hP : P.IsCompletelyPrime) : NoZeroDivisors P.ringCon.Quotient where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    obtain ⟨a, rfl⟩ : ∃ a, P.ringCon.mk' a = x := Quot.exists_rep x
    obtain ⟨b, rfl⟩ : ∃ b, P.ringCon.mk' b = y := Quot.exists_rep y
    rw [← map_mul, ringCon_mk'_eq_zero_iff] at hxy
    rw [ringCon_mk'_eq_zero_iff, ringCon_mk'_eq_zero_iff]
    exact hP.mem_or_mem hxy

/-- If $z \in R$ is a normal element and $P$ is a prime two-sided ideal of $R$, then $z a \in P$
implies $z \in P$ or $a \in P$. -/
lemma mem_or_mem_of_isNormalElement_of_mul_mem {P : TwoSidedIdeal R} {z a : R}
    (hz : Ring.IsNormalElement z) (hP : P.IsPrime) (hza : z * a ∈ P) :
    z ∈ P ∨ a ∈ P := by
  refine hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦ ?_
  obtain ⟨b, hb⟩ := hz.1 r
  rw [hb, _root_.mul_assoc]
  exact P.mul_mem_left b (z * a) hza

/-- If $P$ is a prime two-sided ideal of $R$ and $T \subseteq R$ is a set of normal elements, then
for any element $s \in \mathrm{Submonoid.closure}(T)$ with $s \in P$, there exists $z \in T$ such
that $z \in P$. -/
lemma exists_mem_of_mem_submonoid_closure_of_isPrime {P : TwoSidedIdeal R} {T : Set R}
    (hT : ∀ z ∈ T, Ring.IsNormalElement z) (hP : P.IsPrime) {s : R}
    (hs : s ∈ Submonoid.closure T) (hsP : s ∈ P) :
    ∃ z ∈ T, z ∈ P := by
  induction hs using Submonoid.closure_induction with
  | mem x hx => exact ⟨x, hx, hsP⟩
  | one => exact False.elim (hP.ne_top (P.one_mem_iff.mp hsP))
  | mul x y hx _ ihx ihy =>
    rcases mem_or_mem_of_isNormalElement_of_mul_mem
      (Ring.isNormalElement_of_mem_submonoid_closure hT hx) hP hsP with hxP | hyP
    · exact ihx hxP
    · exact ihy hyP

end TwoSidedIdeal

end PrimeTwoSidedIdeals

section PrimeTwoSidedIdealWitnesses

namespace TwoSidedIdeal

/-- In $\mathbb{Z}$, the principal two-sided ideal $(p)$ generated by any prime natural number $p$
is completely prime. -/
theorem isCompletelyPrime_span_natPrime {p : ℕ} (hp : p.Prime) :
    (span {(p : ℤ)}).IsCompletelyPrime := by
  have hp_norm : Ring.IsNormalElement (p : ℤ) := Ring.isNormalElement_of_commMagma (p : ℤ)
  have hmem (x : ℤ) : x ∈ span {(p : ℤ)} ↔ (p : ℤ) ∣ x :=
    mem_span_singleton_iff_exists_mul_right hp_norm x
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · rw [ne_eq, ← one_mem_iff, hmem]
    intro hdvd
    exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd))
  · rw [hmem] at hab
    rw [hmem, hmem]
    have hab_nat : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp hab
    rw [Int.natAbs_mul, hp.dvd_mul] at hab_nat
    exact hab_nat.imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

/-- In the domain $\mathbb{Z}$, the principal two-sided ideal $(p)$ generated by any prime natural
number $p$ is a height-one prime two-sided ideal. -/
theorem isHeightOnePrime_span_natPrime {p : ℕ} (hp : p.Prime) :
    (span {(p : ℤ)}).IsHeightOnePrime := by
  have hp_norm : Ring.IsNormalElement (p : ℤ) := Ring.isNormalElement_of_commMagma (p : ℤ)
  have hmem (x : ℤ) : x ∈ span {(p : ℤ)} ↔ (p : ℤ) ∣ x :=
    mem_span_singleton_iff_exists_mul_right hp_norm x
  have h_cprime : (span {(p : ℤ)}).IsCompletelyPrime := isCompletelyPrime_span_natPrime hp
  have h_ne_bot : span {(p : ℤ)} ≠ ⊥ :=
    span_singleton_ne_bot_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine isHeightOnePrime_iff_of_isPrimeRing.mpr ⟨h_cprime.isPrime, h_ne_bot, fun Q hQ hQ_lt ↦ ?_⟩
  by_contra hQ_bot
  have hQ_cprime : Q.IsCompletelyPrime := isPrime_iff_isCompletelyPrime.mp hQ
  obtain ⟨x, hxQ, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hQ_bot : ⊥ < Q)
  rw [mem_bot] at hx0
  have hnat_mem : ((x.natAbs : ℕ) : ℤ) ∈ Q := by
    rcases Int.natAbs_eq x with h | h
    · exact h ▸ hxQ
    · rw [← neg_eq_iff_eq_neg.mpr h]
      exact Q.neg_mem hxQ
  have hp_mem_of_pos : ∀ n : ℕ, 0 < n → (n : ℤ) ∈ Q → (p : ℤ) ∈ Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn_pos hnQ
      have hdiv : (p : ℤ) ∣ (n : ℤ) := (hmem (n : ℤ)).mp (hQ_lt.le hnQ)
      rcases Int.ofNat_dvd.mp hdiv with ⟨k, rfl⟩
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn_pos
      rw [Nat.cast_mul] at hnQ
      rcases hQ_cprime.mem_or_mem hnQ with hpQ | hkQ
      · exact hpQ
      · exact ih k (by
          calc k = 1 * k := (one_mul k).symm
            _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hk_pos) hk_pos hkQ
  have hle : span {(p : ℤ)} ≤ Q := by
    rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact hp_mem_of_pos x.natAbs (Int.natAbs_pos.mpr hx0) hnat_mem
  exact lt_irrefl Q (lt_of_lt_of_le hQ_lt hle)

/-- In $\mathbb{Z}$, the principal two-sided ideal $(4)$ is proper. -/
lemma span_four_int_ne_top : span {(4 : ℤ)} ≠ ⊤ := by
  rw [ne_eq, ← one_mem_iff,
    mem_span_singleton_iff_exists_mul_right (Ring.isNormalElement_of_commMagma (4 : ℤ))]
  rintro ⟨a, ha⟩
  omega

/-- In $\mathbb{Z}$, the nonzero proper principal two-sided ideal $(4)$ does not satisfy
`TwoSidedIdeal.IsPrime`. -/
lemma not_isPrime_span_four_int : ¬ (span {(4 : ℤ)}).IsPrime := by
  have h4_norm : Ring.IsNormalElement (4 : ℤ) := Ring.isNormalElement_of_commMagma 4
  intro hP
  have h22 : ∀ r : ℤ, (2 : ℤ) * r * 2 ∈ span {(4 : ℤ)} := fun r ↦
    (mem_span_singleton_iff_exists_mul_right h4_norm _).mpr ⟨r, by omega⟩
  rcases hP.mem_or_mem_of_forall_mul_mul_mem h22 with h2 | h2 <;>
  · rw [mem_span_singleton_iff_exists_mul_right h4_norm] at h2
    rcases h2 with ⟨a, ha⟩
    omega

/-- Over $\mathbb{Z}$, there exists a nonzero two-sided ideal satisfying
`TwoSidedIdeal.IsCompletelyPrime`, witnessed by $(2)$. -/
lemma exists_isCompletelyPrime_int : ∃ I : TwoSidedIdeal ℤ, I ≠ ⊥ ∧ I.IsCompletelyPrime :=
  ⟨span {(2 : ℤ)}, span_singleton_ne_bot_iff.mpr (by decide),
    isCompletelyPrime_span_natPrime Nat.prime_two⟩

/-- Over $\mathbb{Z}$, there exists a nonzero proper two-sided ideal that does not satisfy
`TwoSidedIdeal.IsCompletelyPrime`, witnessed by $(4)$. -/
lemma exists_not_isCompletelyPrime_int :
    ∃ I : TwoSidedIdeal ℤ, I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.IsCompletelyPrime :=
  ⟨span {(4 : ℤ)}, span_singleton_ne_bot_iff.mpr (by decide), span_four_int_ne_top,
    fun h ↦ not_isPrime_span_four_int h.isPrime⟩

/-- Over $\mathbb{Z}$, there exists a nonzero two-sided ideal satisfying `TwoSidedIdeal.IsPrime`,
witnessed by $(2)$. -/
lemma exists_isPrime_int : ∃ I : TwoSidedIdeal ℤ, I ≠ ⊥ ∧ I.IsPrime :=
  ⟨span {(2 : ℤ)}, span_singleton_ne_bot_iff.mpr (by decide),
    (isCompletelyPrime_span_natPrime Nat.prime_two).isPrime⟩

/-- Over $\mathbb{Z}$, there exists a nonzero proper two-sided ideal that does not satisfy
`TwoSidedIdeal.IsPrime`, witnessed by $(4)$. -/
lemma exists_not_isPrime_int : ∃ I : TwoSidedIdeal ℤ, I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.IsPrime :=
  ⟨span {(4 : ℤ)}, span_singleton_ne_bot_iff.mpr (by decide), span_four_int_ne_top,
    not_isPrime_span_four_int⟩

/-- Over $\mathbb{Z}$, there exists a nonzero proper two-sided ideal that does not satisfy
`TwoSidedIdeal.IsHeightOnePrime`, witnessed by $(4)$. -/
lemma exists_not_isHeightOnePrime_int :
    ∃ I : TwoSidedIdeal ℤ, I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.IsHeightOnePrime :=
  ⟨span {(4 : ℤ)}, span_singleton_ne_bot_iff.mpr (by decide), span_four_int_ne_top,
    fun h ↦ not_isPrime_span_four_int h.isPrime⟩

/-- Over the domain $\mathbb{Z}$, there exists a two-sided ideal satisfying
`TwoSidedIdeal.IsHeightOnePrime`. -/
theorem exists_isHeightOnePrime_int : ∃ P : TwoSidedIdeal ℤ, P.IsHeightOnePrime :=
  ⟨span {2}, isHeightOnePrime_span_natPrime Nat.prime_two⟩

/-- In the zero-dimensional ring $\mathbb{Z}/4\mathbb{Z}$, the minimal prime ideal $(2)$ has Krull
height $0$ and therefore does not satisfy `TwoSidedIdeal.IsHeightOnePrime`. -/
lemma not_isHeightOnePrime_span_two_zmod4 :
    ¬ (span {(2 : ZMod 4)}).IsHeightOnePrime := by
  have h2_norm : Ring.IsNormalElement (2 : ZMod 4) := Ring.isNormalElement_of_commMagma 2
  intro hP
  obtain ⟨Q, hQ, hQ_lt⟩ := hP.exists_lt_isPrime
  have hQ_bot : Q = ⊥ := by
    by_contra hQ_ne
    obtain ⟨x, hxQ, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hQ_ne : ⊥ < Q)
    rw [mem_bot] at hx0
    have hx_span : x ∈ span {(2 : ZMod 4)} := hQ_lt.le hxQ
    rw [mem_span_singleton_iff_exists_mul_right h2_norm] at hx_span
    have hx2 : ∀ y : ZMod 4, y ≠ 0 → (∃ a : ZMod 4, y = 2 * a) → y = 2 := by decide
    have h2Q : (2 : ZMod 4) ∈ Q := hx2 x hx0 hx_span ▸ hxQ
    have hle : span {(2 : ZMod 4)} ≤ Q := by
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact h2Q
    exact lt_irrefl Q (lt_of_lt_of_le hQ_lt hle)
  subst hQ_bot
  have h2mul : ∀ r : ZMod 4, (2 : ZMod 4) * r * 2 ∈ (⊥ : TwoSidedIdeal (ZMod 4)) := by
    intro r
    rw [mem_bot]
    revert r
    decide
  rcases hQ.mem_or_mem_of_forall_mul_mul_mem h2mul with h2 | h2 <;>
  · rw [mem_bot] at h2
    exact absurd h2 (by decide)

/-- In $M_2(\mathbb{Z})$, a matrix belongs to the principal two-sided ideal generated by
$2 \cdot I_2$ if and only if every entry is divisible by $2$. -/
lemma mem_span_two_smul_one_matrix_iff {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ span {2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)} ↔ ∀ i j : Fin 2, (2 : ℤ) ∣ A i j := by
  rw [mem_span_singleton_iff_exists_mul_right Ring.isNormalElement_two_smul_one_matrix]
  constructor
  · rintro ⟨B, rfl⟩ i j
    rw [smul_mul_assoc, one_mul]
    exact ⟨B i j, by simp⟩
  · intro h
    refine ⟨Matrix.of fun i j ↦ A i j / 2, ?_⟩
    ext i j
    rw [smul_mul_assoc, one_mul]
    rcases h i j with ⟨k, hk⟩
    simp only [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, Nat.cast_ofNat, hk]
    omega

/-- In the noncommutative matrix ring $M_2(\mathbb{Z})$, the principal two-sided ideal generated by
$2 \cdot I_2$ satisfies `TwoSidedIdeal.IsPrime`. -/
theorem isPrime_span_two_smul_one_matrix :
    (span {2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)}).IsPrime := by
  refine isPrime_iff_forall_mul_mul_mem.mpr ⟨?_, fun A B hAB ↦ ?_⟩
  · rw [ne_eq, ← one_mem_iff, mem_span_two_smul_one_matrix_iff]
    intro h1
    rcases h1 0 0 with ⟨k, hk⟩
    simp only [Matrix.one_apply_eq] at hk
    omega
  · rw [or_iff_not_imp_left, mem_span_two_smul_one_matrix_iff, mem_span_two_smul_one_matrix_iff]
    intro hA i₁ j₁
    push Not at hA
    rcases hA with ⟨i₀, j₀, hA₀⟩
    let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single j₀ i₁ 1
    have hmem := (mem_span_two_smul_one_matrix_iff.mp (hAB E)) i₀ j₁
    have hentry : (A * E * B) i₀ j₁ = A i₀ j₀ * B i₁ j₁ := by
      fin_cases j₀ <;> fin_cases i₁ <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hentry] at hmem
    have hnat : 2 ∣ (A i₀ j₀ * B i₁ j₁).natAbs := Int.ofNat_dvd_left.mp hmem
    rw [Int.natAbs_mul, Nat.prime_two.dvd_mul] at hnat
    rcases hnat with hA_div | hB_div
    · exact False.elim (hA₀ (Int.ofNat_dvd_left.mpr hA_div))
    · exact Int.ofNat_dvd_left.mpr hB_div

/-- In the noncommutative matrix ring $M_2(\mathbb{Z})$, the prime two-sided ideal generated by
$2 \cdot I_2$ does not satisfy `TwoSidedIdeal.IsCompletelyPrime`. -/
theorem not_isCompletelyPrime_span_two_smul_one_matrix :
    ¬ (span {2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)}).IsCompletelyPrime := by
  intro hP
  let E0 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let E1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 1 1
  have hmul : E0 * E1 = 0 := by
    ext i j
    simp [E0, E1, Matrix.mul_apply, Fin.sum_univ_two]
  have hmem : E0 * E1 ∈ span {2 • (1 : Matrix (Fin 2) (Fin 2) ℤ)} := hmul ▸ zero_mem _
  rcases hP.mem_or_mem hmem with h0 | h1
  · rcases (mem_span_two_smul_one_matrix_iff.mp h0) 0 0 with ⟨k, hk⟩
    simp only [E0, Matrix.single_apply_same] at hk
    omega
  · rcases (mem_span_two_smul_one_matrix_iff.mp h1) 1 1 with ⟨k, hk⟩
    simp only [E1, Matrix.single_apply_same] at hk
    omega

/-- Over the noncommutative matrix ring $M_2(\mathbb{Z})$, there exists a nonzero prime two-sided
ideal that is not completely prime, witnessed by $(2 \cdot I_2)$. -/
theorem exists_isPrime_not_isCompletelyPrime_matrix :
    ∃ P : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ),
      P ≠ ⊥ ∧ P.IsPrime ∧ ¬ P.IsCompletelyPrime :=
  ⟨span {2 • 1}, span_singleton_ne_bot_iff.mpr Ring.two_smul_one_matrix_ne_zero,
    isPrime_span_two_smul_one_matrix, not_isCompletelyPrime_span_two_smul_one_matrix⟩

end TwoSidedIdeal

end PrimeTwoSidedIdealWitnesses
