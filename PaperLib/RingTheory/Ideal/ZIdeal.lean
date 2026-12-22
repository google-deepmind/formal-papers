module

public import PaperLib.RingTheory.Ideal.ZZeroIdeal

/-!
# $z$-Closure, BZI-Semirings, $z$-Prime Ideals, and $z$-Radical Foundations

This module builds general commutative-semiring ideal theory on top of `Ideal.IsZIdeal`
(`PaperLib.Topology.Separation.PSpace`) and `Ideal.maximalIdealInter`
(`PaperLib.RingTheory.Ideal.ZZeroIdeal`):

1. **Power invariance, $z$-closure, and colon stability**: proves `maximalIdealInter (x ^ n) =
   maximalIdealInter x` for `0 < n`, defines the hull operator `Ideal.zClosure` and its bundled
   `ClosureOperator` (`Ideal.zClosureOperator`), proves colon-ideal stability `IsZIdeal.colon_set`,
   establishes `(A.zClosure * B.zClosure).zClosure = (A * B).zClosure` and
   `(A ⊓ B).zClosure = A.zClosure ⊓ B.zClosure`, and proves
   `maximalIdealInter a = (span {a}).zClosure`.
2. **BZI-semirings**: defines `Ring.IsBZISemiring`, proves equivalence with product closure of
   $z$-ideals (`Ring.isBZISemiring_iff_forall_isZIdeal_mul`, showing `I * J = I ⊓ J` for $z$-ideals
   in a bzi-semiring), establishes sufficiency for semifields and commutative von Neumann regular
   rings, and separates `ℤ` and the non-ring semiring `ℕ` (`Int.not_isBZISemiring`,
   `Nat.not_isBZISemiring`).
3. **$z$-maximal, $z$-semiprime, $z$-prime, and $z$-strongly irreducible ideals**: defines
   `Ideal.IsZMaximal`, `Ideal.IsZSemiprime`, `Ideal.IsZPrime`, `Ideal.IsStronglyIrreducible`, and
   `Ideal.IsZStronglyIrreducible` with `_def`/`_iff` APIs, Krull-type multiplicative separation by
   prime $z$-ideals (`Ideal.exists_isPrime_isZIdeal_le_disjoint`), and `IsZStronglyIrreducible`
   implying `IsStronglyIrreducible`.
4. **$z$-radical definitions and isomorphism invariance**: defines `Ideal.zRadical` and
   `Ideal.IsZRadical` and transports every operator and predicate along semiring equivalences.

## Main declarations

- `Ideal.maximalIdealInter_pow`, `Ideal.maximalIdealInter_le_of_mem`, `Ideal.zClosure`,
  `Ideal.zClosure_def`, `Ideal.mem_zClosure_iff`, `Ideal.zClosure_isZIdeal`, `Ideal.le_zClosure`,
  `Ideal.zClosure_mono`, `Ideal.zClosure_le_iff`, `Ideal.IsZIdeal.zClosure_eq`,
  `Ideal.zClosure_idem`, `Ideal.zClosure_eq_self_iff`, `Ideal.zClosure_top`,
  `Ideal.zClosureOperator`, `Ideal.zClosureOperator_apply`,
  `Ideal.maximalIdealInter_eq_zClosure_span`, `Ideal.zClosure_maximalIdealInter`,
  `Ideal.IsZIdeal.colon_set`, `Ideal.zClosure_mul_zClosure_le`,
  `Ideal.zClosure_zClosure_mul_zClosure`, `Ideal.zClosure_inf`.
- `Ring.IsBZISemiring`, `Ring.isBZISemiring_def`, `Ring.isBZISemiring_iff`,
  `Ring.isBZISemiring_iff_mul_self`, `Ring.IsBZISemiring.mul_eq_inf_of_isZIdeal`,
  `Ring.isBZISemiring_iff_forall_isZIdeal_mul`, `Ring.IsBZISemiring.of_semifield`,
  `Ring.IsBZISemiring.of_isVonNeumannRegular`, `Int.not_isBZISemiring`, `Nat.not_isBZISemiring`.
- `Ideal.IsZMaximal`, `Ideal.isZMaximal_def`, `Ideal.isZMaximal_iff`,
  `Ideal.IsZSemiprime`, `Ideal.isZSemiprime_def`, `Ideal.isZSemiprime_iff`,
  `Ideal.IsZPrime`, `Ideal.isZPrime_def`, `Ideal.isZPrime_iff`, `Ideal.IsZPrime.isZSemiprime`,
  `Ideal.IsStronglyIrreducible`, `Ideal.isStronglyIrreducible_def`,
  `Ideal.isStronglyIrreducible_iff`, `Ideal.IsPrime.isStronglyIrreducible`,
  `Ideal.IsZStronglyIrreducible`, `Ideal.isZStronglyIrreducible_def`,
  `Ideal.isZStronglyIrreducible_iff`, `Ideal.IsZStronglyIrreducible.isStronglyIrreducible`,
  `Ideal.exists_isPrime_isZIdeal_le_disjoint`.
- `Ideal.zRadical`, `Ideal.zRadical_def`, `Ideal.mem_zRadical_iff`, `Ideal.zRadical_top`,
  `Ideal.IsZRadical`, `Ideal.isZRadical_def`, `Ideal.isZRadical_iff`.
- `RingEquiv.map_zClosure`, `RingEquiv.map_maximalIdealInter`, `RingEquiv.isBZISemiring_iff`,
  `RingEquiv.isZMaximal_map_iff`, `RingEquiv.isZSemiprime_map_iff`, `RingEquiv.isZPrime_map_iff`,
  `RingEquiv.isStronglyIrreducible_map_iff`, `RingEquiv.isZStronglyIrreducible_map_iff`,
  `RingEquiv.map_zRadical`, `RingEquiv.isZRadical_map_iff`.

## References

* Ahmed Maatallah, Amartya Goswami, *Further remarks on $z$-ideals of semirings*,
  arXiv:2505.06360 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Ideal

/-! ### 1. Power Invariance, $z$-Closure, and Colon Stability -/

section ZClosure

variable {R : Type*} [CommSemiring R]

/-- For every element `x : R` and positive exponent `0 < n`, `maximalIdealInter (x ^ n)` equals
`maximalIdealInter x`. -/
theorem maximalIdealInter_pow {x : R} {n : ℕ} (hn : 0 < n) :
    maximalIdealInter (x ^ n) = maximalIdealInter x := by
  ext b
  simp only [mem_maximalIdealInter_iff]
  refine ⟨fun h 𝔪 hm hx ↦ h hm (𝔪.pow_mem_of_mem hx n hn),
    fun h 𝔪 hm hxn ↦ h hm (hm.isPrime.mem_of_pow_mem n hxn)⟩

/-- If `b ∈ maximalIdealInter a`, then `maximalIdealInter b ≤ maximalIdealInter a`. -/
theorem maximalIdealInter_le_of_mem {a b : R} (hb : b ∈ maximalIdealInter a) :
    maximalIdealInter b ≤ maximalIdealInter a := by
  intro c hc
  rw [mem_maximalIdealInter_iff] at hc ⊢
  intro 𝔪 hm ha
  exact hc hm (mem_maximalIdealInter_iff.mp hb hm ha)

/-- The *$z$-closure* $\mathrm{c}\ell_z(A) := \bigcap \{ Z \in \mathrm{Id}_z(R) \mid A \subseteq Z
\}$ of an ideal `A : Ideal R`, the least ring $z$-ideal containing `A`. -/
@[expose]
def zClosure (A : Ideal R) : Ideal R :=
  sInf {Z : Ideal R | Z.IsZIdeal ∧ A ≤ Z}

/-- Definitional unfolding of `Ideal.zClosure`. -/
lemma zClosure_def (A : Ideal R) :
    A.zClosure = sInf {Z : Ideal R | Z.IsZIdeal ∧ A ≤ Z} := rfl

/-- Membership characterization for `Ideal.zClosure`. -/
@[grind =]
theorem mem_zClosure_iff {A : Ideal R} {x : R} :
    x ∈ A.zClosure ↔ ∀ ⦃Z : Ideal R⦄, Z.IsZIdeal → A ≤ Z → x ∈ Z := by
  simp only [zClosure_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- For every ideal `A : Ideal R`, `A.zClosure` is a ring $z$-ideal. -/
theorem zClosure_isZIdeal (A : Ideal R) : A.zClosure.IsZIdeal :=
  IsZIdeal.sInf fun _ hZ ↦ hZ.1

/-- Every ideal `A : Ideal R` is contained in its $z$-closure `A.zClosure`. -/
theorem le_zClosure (A : Ideal R) : A ≤ A.zClosure :=
  le_sInf fun _ hZ ↦ hZ.2

/-- $z$-closure is monotone with respect to ideal inclusion. -/
theorem zClosure_mono {A B : Ideal R} (h : A ≤ B) : A.zClosure ≤ B.zClosure :=
  le_sInf fun _ hZ ↦ sInf_le ⟨hZ.1, h.trans hZ.2⟩

/-- Universal property of $z$-closure: `A.zClosure ≤ Z ↔ A ≤ Z` whenever `Z.IsZIdeal`. -/
theorem zClosure_le_iff {A Z : Ideal R} (hZ : Z.IsZIdeal) : A.zClosure ≤ Z ↔ A ≤ Z :=
  ⟨(le_zClosure A).trans, fun h ↦ sInf_le ⟨hZ, h⟩⟩

/-- Every ring $z$-ideal coincides with its own $z$-closure. -/
theorem IsZIdeal.zClosure_eq {Z : Ideal R} (hZ : Z.IsZIdeal) : Z.zClosure = Z :=
  le_antisymm ((zClosure_le_iff hZ).mpr le_rfl) (le_zClosure Z)

/-- $z$-closure is idempotent: `A.zClosure.zClosure = A.zClosure`. -/
@[simp]
theorem zClosure_idem (A : Ideal R) : A.zClosure.zClosure = A.zClosure :=
  (zClosure_isZIdeal A).zClosure_eq

/-- An ideal coincides with its $z$-closure if and only if it is a ring $z$-ideal. -/
theorem zClosure_eq_self_iff {A : Ideal R} : A.zClosure = A ↔ A.IsZIdeal :=
  ⟨fun h ↦ h ▸ zClosure_isZIdeal A, fun h ↦ h.zClosure_eq⟩

/-- The $z$-closure of the improper ideal `⊤` is `⊤`. -/
@[simp]
theorem zClosure_top : (⊤ : Ideal R).zClosure = ⊤ :=
  IsZIdeal.top.zClosure_eq

variable (R) in
/-- `Ideal.zClosure` packaged as a `ClosureOperator` on `Ideal R`. -/
@[expose]
def zClosureOperator : ClosureOperator (Ideal R) where
  toFun := zClosure
  monotone' _ _ := zClosure_mono
  le_closure' := le_zClosure
  idempotent' := zClosure_idem

/-- Evaluating `Ideal.zClosureOperator R` at `A` yields `A.zClosure`. -/
@[simp, grind =]
theorem zClosureOperator_apply (A : Ideal R) : zClosureOperator R A = A.zClosure := rfl

/-- The basic $z$-ideal `maximalIdealInter a` coincides with the $z$-closure `(span {a}).zClosure`
of the principal ideal generated by `a`. -/
theorem maximalIdealInter_eq_zClosure_span (a : R) :
    maximalIdealInter a = (span {a}).zClosure := by
  refine le_antisymm ?_ (sInf_le ⟨maximalIdealInter_isZIdeal a,
    span_le.mpr (Set.singleton_subset_iff.mpr (mem_maximalIdealInter_self a))⟩)
  exact (isZIdeal_iff_maximalIdealInter_le.mp (zClosure_isZIdeal _)) a
    (le_zClosure _ (subset_span rfl))

/-- Taking the $z$-closure of `maximalIdealInter a` leaves it unchanged. -/
@[simp]
theorem zClosure_maximalIdealInter (a : R) :
    (maximalIdealInter a).zClosure = maximalIdealInter a :=
  (maximalIdealInter_isZIdeal a).zClosure_eq

/-- **Colon stability of $z$-ideals**: for any ring $z$-ideal `Z` and subset `S : Set R`, the
colon ideal `Z.colon S` is again a ring $z$-ideal. -/
theorem IsZIdeal.colon_set {Z : Ideal R} (hZ : Z.IsZIdeal) (S : Set R) :
    (Z.colon S).IsZIdeal := by
  rw [isZIdeal_iff]
  intro a b ha hmax
  rw [Submodule.mem_colon] at ha ⊢
  intro s hs
  rw [smul_eq_mul]
  refine hZ (by simpa [smul_eq_mul] using ha s hs) fun 𝔪 hm hmas ↦ ?_
  rcases hm.isPrime.mem_or_mem hmas with ha𝔪 | hs𝔪
  · exact 𝔪.mul_mem_right s (hmax hm ha𝔪)
  · exact 𝔪.mul_mem_left b hs𝔪

/-- Multiplication of $z$-closures lies inside the $z$-closure of the product:
`A.zClosure * B.zClosure ≤ (A * B).zClosure`. -/
theorem zClosure_mul_zClosure_le (A B : Ideal R) :
    A.zClosure * B.zClosure ≤ (A * B).zClosure := by
  set W : Ideal R := (A * B).zClosure
  have hW : W.IsZIdeal := zClosure_isZIdeal (A * B)
  have hAB : A * B ≤ W := le_zClosure (A * B)
  have hleft : ∀ b ∈ B, A.zClosure ≤ W.colon {b} := fun b hb ↦ by
    refine (zClosure_le_iff (hW.colon_set {b})).mpr fun a ha ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact hAB (mul_mem_mul ha hb)
  have hright : ∀ u ∈ A.zClosure, B.zClosure ≤ W.colon {u} := fun u hu ↦ by
    refine (zClosure_le_iff (hW.colon_set {u})).mpr fun b hb ↦ ?_
    have hub : u ∈ W.colon {b} := hleft b hb hu
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hub ⊢
    rwa [mul_comm]
  exact mul_le.mpr fun u hu v hv ↦ by
    have hvW : v ∈ W.colon {u} := hright u hu hv
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hvW

/-- Product stabilization for $z$-closure:
`(A.zClosure * B.zClosure).zClosure = (A * B).zClosure`. -/
@[simp]
theorem zClosure_zClosure_mul_zClosure (A B : Ideal R) :
    (A.zClosure * B.zClosure).zClosure = (A * B).zClosure :=
  le_antisymm ((zClosure_le_iff (zClosure_isZIdeal (A * B))).mpr (zClosure_mul_zClosure_le A B))
    (zClosure_mono (mul_mono (le_zClosure A) (le_zClosure B)))

/-- $z$-closure commutes with binary ideal intersections:
`(A ⊓ B).zClosure = A.zClosure ⊓ B.zClosure`. -/
theorem zClosure_inf (A B : Ideal R) : (A ⊓ B).zClosure = A.zClosure ⊓ B.zClosure := by
  refine le_antisymm (le_inf (zClosure_mono inf_le_left) (zClosure_mono inf_le_right)) ?_
  intro x hx
  have hsq : x ^ 2 ∈ (A ⊓ B).zClosure := by
    rw [pow_two]
    exact zClosure_mono mul_le_inf (zClosure_mul_zClosure_le A B (mul_mem_mul hx.1 hx.2))
  exact (zClosure_isZIdeal (A ⊓ B)).isRadical ⟨2, hsq⟩

end ZClosure

end Ideal

/-! ### 2. BZI-Semirings and Product Closure of $z$-Ideals -/

section BZISemiring

namespace Ring

/-- A commutative semiring `R` is a *bzi-semiring* (basic $z$-ideal idempotent semiring) if
every basic $z$-ideal `Ideal.maximalIdealInter x` is idempotent: `(maximalIdealInter x) ^ 2 =
maximalIdealInter x`. -/
class IsBZISemiring (R : Type*) [CommSemiring R] : Prop where
  /-- Every basic $z$-ideal is idempotent under ideal squaring. -/
  maximalIdealInter_sq : ∀ x : R, Ideal.maximalIdealInter x ^ 2 = Ideal.maximalIdealInter x

variable {R : Type*} [CommSemiring R]

/-- Definitional unfolding of `Ring.IsBZISemiring`. -/
lemma isBZISemiring_def :
    IsBZISemiring R ↔ ∀ x : R, Ideal.maximalIdealInter x ^ 2 = Ideal.maximalIdealInter x :=
  ⟨fun h ↦ h.maximalIdealInter_sq, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Ring.IsBZISemiring`. -/
@[grind =]
theorem isBZISemiring_iff :
    IsBZISemiring R ↔ ∀ x : R, Ideal.maximalIdealInter x ^ 2 = Ideal.maximalIdealInter x :=
  isBZISemiring_def

/-- Self-product characterization of `Ring.IsBZISemiring`. -/
theorem isBZISemiring_iff_mul_self :
    IsBZISemiring R ↔
      ∀ x : R, Ideal.maximalIdealInter x * Ideal.maximalIdealInter x =
        Ideal.maximalIdealInter x := by
  simp only [isBZISemiring_iff, pow_two]

/-- In a bzi-semiring, the product of any two ring $z$-ideals coincides with their intersection. -/
theorem IsBZISemiring.mul_eq_inf_of_isZIdeal [IsBZISemiring R] {I J : Ideal R}
    (hI : I.IsZIdeal) (hJ : J.IsZIdeal) : I * J = I ⊓ J := by
  refine le_antisymm Ideal.mul_le_inf fun x ⟨hxI, hxJ⟩ ↦ ?_
  have hMI : Ideal.maximalIdealInter x ≤ I :=
    Ideal.isZIdeal_iff_maximalIdealInter_le.mp hI x hxI
  have hMJ : Ideal.maximalIdealInter x ≤ J :=
    Ideal.isZIdeal_iff_maximalIdealInter_le.mp hJ x hxJ
  have hsq : Ideal.maximalIdealInter x ≤ I * J := by
    rw [← IsBZISemiring.maximalIdealInter_sq x, pow_two]
    exact Ideal.mul_mono hMI hMJ
  exact hsq (Ideal.mem_maximalIdealInter_self x)

/-- **BZI product-closure theorem**: a commutative semiring `R` is a bzi-semiring if and only if
the product `I * J` of any two ring $z$-ideals of `R` is again a ring $z$-ideal. -/
theorem isBZISemiring_iff_forall_isZIdeal_mul :
    IsBZISemiring R ↔ ∀ ⦃I J : Ideal R⦄, I.IsZIdeal → J.IsZIdeal → (I * J).IsZIdeal := by
  refine ⟨fun h _ _ hI hJ ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · have : IsBZISemiring R := h
    rw [IsBZISemiring.mul_eq_inf_of_isZIdeal hI hJ]
    exact hI.inf hJ
  · refine le_antisymm
      (pow_two (Ideal.maximalIdealInter x) ▸ Ideal.mul_le_inf.trans inf_le_left) ?_
    have hz : (Ideal.maximalIdealInter x ^ 2).IsZIdeal := by
      rw [pow_two]
      exact h (Ideal.maximalIdealInter_isZIdeal x) (Ideal.maximalIdealInter_isZIdeal x)
    have hx2 : x ^ 2 ∈ Ideal.maximalIdealInter x ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul (Ideal.mem_maximalIdealInter_self x)
        (Ideal.mem_maximalIdealInter_self x)
    exact Ideal.isZIdeal_iff_maximalIdealInter_le.mp hz x (hz.isRadical ⟨2, hx2⟩)

/-- Every semifield (in particular, every field) is a bzi-semiring. -/
theorem IsBZISemiring.of_semifield {K : Type*} [Semifield K] : IsBZISemiring K := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 : Ideal.maximalIdealInter (0 : K) = ⊥ :=
      eq_bot_iff.mpr (sInf_le ⟨Ideal.bot_isMaximal, Ideal.zero_mem _⟩)
    rw [h0, pow_two, Ideal.bot_mul]
  · have htop : Ideal.maximalIdealInter x = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ Ideal.mem_maximalIdealInter_iff.mpr fun 𝔪 hm hxm ↦
        (hm.ne_top (𝔪.eq_top_of_isUnit_mem hxm (Ne.isUnit hx))).elim
    rw [htop, pow_two, Ideal.top_mul]

/-- Every commutative von Neumann regular ring is a bzi-semiring. -/
theorem IsBZISemiring.of_isVonNeumannRegular {A : Type*} [CommRing A]
    [Ring.IsVonNeumannRegular A] : IsBZISemiring A := by
  refine ⟨fun x ↦ le_antisymm
    (pow_two (Ideal.maximalIdealInter x) ▸ Ideal.mul_le_inf.trans inf_le_left) fun a ha ↦ ?_⟩
  obtain ⟨y, hy⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
  rw [pow_two, ← hy, mul_assoc]
  exact Ideal.mul_mem_mul ha (Ideal.mul_mem_left _ y ha)

end Ring

/-- The ring of integers `ℤ` is not a bzi-semiring, since `maximalIdealInter 2 = span {2}` is not
idempotent (`(2)^2 = (4) ≠ (2)`). -/
theorem Int.not_isBZISemiring : ¬ Ring.IsBZISemiring ℤ := by
  intro h
  have h2_mem : (2 : ℤ) ∈ Ideal.maximalIdealInter (2 : ℤ) ^ 2 := by
    rw [h.maximalIdealInter_sq 2]
    exact Ideal.mem_maximalIdealInter_self 2
  have hle : Ideal.maximalIdealInter (2 : ℤ) ≤ Ideal.span {(2 : ℤ)} :=
    Ideal.isZIdeal_iff_maximalIdealInter_le.mp Int.isZIdeal_span_two 2
      (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  have h2_span4 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} ^ 2 := by
    rw [pow_two] at h2_mem ⊢
    exact Ideal.mul_mono hle hle h2_mem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2_span4
  obtain ⟨k, hk⟩ := h2_span4
  omega

/-- The commutative semiring `ℕ` (a genuine non-ring semiring) is not a bzi-semiring. -/
theorem Nat.not_isBZISemiring : ¬ Ring.IsBZISemiring ℕ := by
  intro h
  have h2_sq : (2 : ℕ) ∈ Ideal.maximalIdealInter (2 : ℕ) ^ 2 := by
    rw [h.maximalIdealInter_sq 2]
    exact Ideal.mem_maximalIdealInter_self 2
  have hspan_ne : Ideal.span {(2 : ℕ)} ≠ ⊤ := fun htop ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
      (htop ▸ Submodule.mem_top : (1 : ℕ) ∈ Ideal.span {(2 : ℕ)})
    omega
  obtain ⟨𝔪, hm_max, hm_ge⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : ℕ)}) hspan_ne
  have hm_le : Ideal.maximalIdealInter (2 : ℕ) ≤ 𝔪 :=
    sInf_le ⟨hm_max, hm_ge (Ideal.subset_span (Set.mem_singleton (2 : ℕ)))⟩
  have h1_notMem : (1 : ℕ) ∉ Ideal.maximalIdealInter (2 : ℕ) := fun h1 ↦
    hm_max.ne_top (𝔪.eq_top_of_isUnit_mem (hm_le h1) isUnit_one)
  let J : Ideal ℕ :=
    { carrier := {n : ℕ | n = 0 ∨ 4 ≤ n}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      smul_mem' := by
        intro c a ha
        change c * a = 0 ∨ 4 ≤ c * a
        rcases eq_or_ne c 0 with rfl | hc
        · exact Or.inl (zero_mul a)
        · rcases ha with rfl | ha
          · exact Or.inl (mul_zero c)
          · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
            exact Or.inr (by nlinarith) }
  have hsq_le : Ideal.maximalIdealInter (2 : ℕ) ^ 2 ≤ J := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    have ha_cases : a = 0 ∨ 2 ≤ a := by
      rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inl rfl
      · refine Or.inr (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero ha0) ?_)
        rintro rfl
        exact h1_notMem ha
    have hb_cases : b = 0 ∨ 2 ≤ b := by
      rcases eq_or_ne b 0 with rfl | hb0
      · exact Or.inl rfl
      · refine Or.inr (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hb0) ?_)
        rintro rfl
        exact h1_notMem hb
    change a * b = 0 ∨ 4 ≤ a * b
    rcases ha_cases with rfl | ha2 <;> rcases hb_cases with rfl | hb2
    · exact Or.inl rfl
    · exact Or.inl (zero_mul b)
    · exact Or.inl (mul_zero a)
    · exact Or.inr (by nlinarith)
  rcases hsq_le h2_sq with h0 | h4 <;> omega

end BZISemiring

/-! ### 3. $z$-Maximal, $z$-Semiprime, $z$-Prime, Strongly Irreducible, and $z$-Radical Classes -/

namespace Ideal

section IdealClasses

variable {R : Type*} [CommSemiring R]

/-- An ideal `I : Ideal R` is *$z$-maximal* if it is a proper ring $z$-ideal not properly
contained in any other proper ring $z$-ideal. -/
@[expose]
def IsZMaximal (I : Ideal R) : Prop :=
  I.IsZIdeal ∧ I ≠ ⊤ ∧ ∀ ⦃J : Ideal R⦄, J.IsZIdeal → J ≠ ⊤ → I ≤ J → I = J

/-- Definitional unfolding of `Ideal.IsZMaximal`. -/
lemma isZMaximal_def (I : Ideal R) :
    I.IsZMaximal ↔ I.IsZIdeal ∧ I ≠ ⊤ ∧ ∀ ⦃J : Ideal R⦄, J.IsZIdeal → J ≠ ⊤ → I ≤ J → I = J :=
  Iff.rfl

/-- Equivalence characterization of `Ideal.IsZMaximal`. -/
@[grind =]
theorem isZMaximal_iff {I : Ideal R} :
    I.IsZMaximal ↔ I.IsZIdeal ∧ I ≠ ⊤ ∧ ∀ ⦃J : Ideal R⦄, J.IsZIdeal → J ≠ ⊤ → I ≤ J → I = J :=
  Iff.rfl

/-- Every $z$-maximal ideal is a ring $z$-ideal. -/
theorem IsZMaximal.isZIdeal {I : Ideal R} (hI : I.IsZMaximal) : I.IsZIdeal := hI.1

/-- Every $z$-maximal ideal is proper. -/
theorem IsZMaximal.ne_top {I : Ideal R} (hI : I.IsZMaximal) : I ≠ ⊤ := hI.2.1

/-- A $z$-maximal ideal coincides with any proper ring $z$-ideal containing it. -/
theorem IsZMaximal.eq_of_le {I J : Ideal R} (hI : I.IsZMaximal) (hJ : J.IsZIdeal)
    (hJne : J ≠ ⊤) (hIJ : I ≤ J) : I = J :=
  hI.2.2 hJ hJne hIJ

/-- An ideal `P : Ideal R` is *$z$-semiprime* if it is a proper ring $z$-ideal such that
`A ^ 2 ≤ P` implies `A ≤ P` for every ring $z$-ideal `A`. -/
@[expose]
def IsZSemiprime (P : Ideal R) : Prop :=
  P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, A.IsZIdeal → A ^ 2 ≤ P → A ≤ P

/-- Definitional unfolding of `Ideal.IsZSemiprime`. -/
lemma isZSemiprime_def (P : Ideal R) :
    P.IsZSemiprime ↔ P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, A.IsZIdeal → A ^ 2 ≤ P → A ≤ P :=
  Iff.rfl

/-- Equivalence characterization of `Ideal.IsZSemiprime`. -/
@[grind =]
theorem isZSemiprime_iff {P : Ideal R} :
    P.IsZSemiprime ↔ P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A : Ideal R⦄, A.IsZIdeal → A ^ 2 ≤ P → A ≤ P :=
  Iff.rfl

/-- Every $z$-semiprime ideal is a ring $z$-ideal. -/
theorem IsZSemiprime.isZIdeal {P : Ideal R} (hP : P.IsZSemiprime) : P.IsZIdeal := hP.1

/-- Every $z$-semiprime ideal is proper. -/
theorem IsZSemiprime.ne_top {P : Ideal R} (hP : P.IsZSemiprime) : P ≠ ⊤ := hP.2.1

/-- If `P` is $z$-semiprime and `A` is a ring $z$-ideal with `A ^ 2 ≤ P`, then `A ≤ P`. -/
theorem IsZSemiprime.le_of_sq_le {P A : Ideal R} (hP : P.IsZSemiprime) (hA : A.IsZIdeal)
    (hAP : A ^ 2 ≤ P) : A ≤ P :=
  hP.2.2 hA hAP

/-- An ideal `P : Ideal R` is *$z$-prime* if it is a proper ring $z$-ideal such that
`A * B ≤ P` implies `A ≤ P` or `B ≤ P` for all ring $z$-ideals `A` and `B`. -/
@[expose]
def IsZPrime (P : Ideal R) : Prop :=
  P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A.IsZIdeal → B.IsZIdeal → A * B ≤ P → A ≤ P ∨ B ≤ P

/-- Definitional unfolding of `Ideal.IsZPrime`. -/
lemma isZPrime_def (P : Ideal R) :
    P.IsZPrime ↔
      P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A.IsZIdeal → B.IsZIdeal → A * B ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Equivalence characterization of `Ideal.IsZPrime`. -/
@[grind =]
theorem isZPrime_iff {P : Ideal R} :
    P.IsZPrime ↔
      P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A.IsZIdeal → B.IsZIdeal → A * B ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Every $z$-prime ideal is a ring $z$-ideal. -/
theorem IsZPrime.isZIdeal {P : Ideal R} (hP : P.IsZPrime) : P.IsZIdeal := hP.1

/-- Every $z$-prime ideal is proper. -/
theorem IsZPrime.ne_top {P : Ideal R} (hP : P.IsZPrime) : P ≠ ⊤ := hP.2.1

/-- If `P` is $z$-prime and `A, B` are ring $z$-ideals with `A * B ≤ P`, then `A ≤ P ∨ B ≤ P`. -/
theorem IsZPrime.mul_le {P A B : Ideal R} (hP : P.IsZPrime) (hA : A.IsZIdeal) (hB : B.IsZIdeal)
    (hABP : A * B ≤ P) : A ≤ P ∨ B ≤ P :=
  hP.2.2 hA hB hABP

/-- Every $z$-prime ideal is $z$-semiprime. -/
theorem IsZPrime.isZSemiprime {P : Ideal R} (hP : P.IsZPrime) : P.IsZSemiprime :=
  ⟨hP.isZIdeal, hP.ne_top, fun A hA hsq ↦
    (hP.mul_le hA hA (pow_two A ▸ hsq)).elim id id⟩

/-- An ideal `P : Ideal R` is *strongly irreducible* if it is proper and `A ⊓ B ≤ P` implies
`A ≤ P` or `B ≤ P` for all ideals `A, B : Ideal R`. -/
@[expose]
def IsStronglyIrreducible (P : Ideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A ⊓ B ≤ P → A ≤ P ∨ B ≤ P

/-- Definitional unfolding of `Ideal.IsStronglyIrreducible`. -/
lemma isStronglyIrreducible_def (P : Ideal R) :
    P.IsStronglyIrreducible ↔ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A ⊓ B ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Equivalence characterization of `Ideal.IsStronglyIrreducible`. -/
@[grind =]
theorem isStronglyIrreducible_iff {P : Ideal R} :
    P.IsStronglyIrreducible ↔ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A ⊓ B ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Every strongly irreducible ideal is proper. -/
theorem IsStronglyIrreducible.ne_top {P : Ideal R} (hP : P.IsStronglyIrreducible) : P ≠ ⊤ := hP.1

/-- If `P` is strongly irreducible and `A ⊓ B ≤ P`, then `A ≤ P ∨ B ≤ P`. -/
theorem IsStronglyIrreducible.inf_le {P A B : Ideal R} (hP : P.IsStronglyIrreducible)
    (hABP : A ⊓ B ≤ P) : A ≤ P ∨ B ≤ P :=
  hP.2 hABP

/-- Every prime ideal of a commutative semiring is strongly irreducible. -/
theorem IsPrime.isStronglyIrreducible {P : Ideal R} (hP : P.IsPrime) : P.IsStronglyIrreducible :=
  ⟨hP.ne_top, fun _ _ h ↦ hP.inf_le.mp h⟩

/-- An ideal `P : Ideal R` is *$z$-strongly irreducible* if it is a proper ring $z$-ideal such that
`A ⊓ B ≤ P` implies `A ≤ P` or `B ≤ P` for all ring $z$-ideals `A` and `B`. -/
@[expose]
def IsZStronglyIrreducible (P : Ideal R) : Prop :=
  P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A.IsZIdeal → B.IsZIdeal → A ⊓ B ≤ P → A ≤ P ∨ B ≤ P

/-- Definitional unfolding of `Ideal.IsZStronglyIrreducible`. -/
lemma isZStronglyIrreducible_def (P : Ideal R) :
    P.IsZStronglyIrreducible ↔
      P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A.IsZIdeal → B.IsZIdeal → A ⊓ B ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Equivalence characterization of `Ideal.IsZStronglyIrreducible`. -/
@[grind =]
theorem isZStronglyIrreducible_iff {P : Ideal R} :
    P.IsZStronglyIrreducible ↔
      P.IsZIdeal ∧ P ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A.IsZIdeal → B.IsZIdeal → A ⊓ B ≤ P → A ≤ P ∨ B ≤ P :=
  Iff.rfl

/-- Every $z$-strongly irreducible ideal is a ring $z$-ideal. -/
theorem IsZStronglyIrreducible.isZIdeal {P : Ideal R} (hP : P.IsZStronglyIrreducible) :
    P.IsZIdeal :=
  hP.1

/-- Every $z$-strongly irreducible ideal is proper. -/
theorem IsZStronglyIrreducible.ne_top {P : Ideal R} (hP : P.IsZStronglyIrreducible) : P ≠ ⊤ :=
  hP.2.1

/-- If `P` is $z$-strongly irreducible and `A, B` are ring $z$-ideals with `A ⊓ B ≤ P`, then
`A ≤ P ∨ B ≤ P`. -/
theorem IsZStronglyIrreducible.inf_le {P A B : Ideal R} (hP : P.IsZStronglyIrreducible)
    (hA : A.IsZIdeal) (hB : B.IsZIdeal) (hABP : A ⊓ B ≤ P) : A ≤ P ∨ B ≤ P :=
  hP.2.2 hA hB hABP

/-- Every $z$-strongly irreducible ideal of a commutative semiring is strongly irreducible. -/
theorem IsZStronglyIrreducible.isStronglyIrreducible {P : Ideal R}
    (hP : P.IsZStronglyIrreducible) : P.IsStronglyIrreducible := by
  refine ⟨hP.ne_top, fun A B hAB ↦ ?_⟩
  have hcl : A.zClosure ⊓ B.zClosure ≤ P := by
    rw [← zClosure_inf]
    exact (zClosure_le_iff hP.isZIdeal).mpr hAB
  exact (hP.inf_le (zClosure_isZIdeal A) (zClosure_isZIdeal B) hcl).imp
    (fun h ↦ (le_zClosure A).trans h) (fun h ↦ (le_zClosure B).trans h)

/-- **Krull $z$-prime separation**: if `A : Ideal R` is a ring $z$-ideal disjoint from a
multiplicative submonoid `M : Submonoid R`, then there exists a prime $z$-ideal `P` containing `A`
and disjoint from `M`. -/
theorem exists_isPrime_isZIdeal_le_disjoint {A : Ideal R} {M : Submonoid R}
    (hA : A.IsZIdeal) (hdisj : Disjoint (A : Set R) M) :
    ∃ P : Ideal R, A ≤ P ∧ P.IsPrime ∧ P.IsZIdeal ∧ Disjoint (P : Set R) M := by
  let ℱ : Set (Ideal R) := {J : Ideal R | A ≤ J ∧ J.IsZIdeal ∧ Disjoint (J : Set R) M}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ≤ ·) C → ∀ J ∈ C, ∃ ub ∈ ℱ, ∀ K ∈ C, K ≤ ub := by
    intro C hCF hC J₀ hJ₀
    refine ⟨sSup C, ⟨(hCF hJ₀).1.trans (le_sSup hJ₀), ?_, ?_⟩, fun _ hK ↦ le_sSup hK⟩
    · rw [isZIdeal_iff]
      intro a b ha hmax
      obtain ⟨J, hJC, haJ⟩ :=
        (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp ha
      exact le_sSup hJC ((hCF hJC).2.1 haJ hmax)
    · rw [Set.disjoint_left]
      intro m hmU hmM
      obtain ⟨J, hJC, hmJ⟩ :=
        (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp hmU
      exact Set.disjoint_left.mp (hCF hJC).2.2 hmJ hmM
  obtain ⟨P, hPA, hPmax⟩ := zorn_le_nonempty₀ ℱ hchain A ⟨le_rfl, hA, hdisj⟩
  have hP_prop : P ∈ ℱ := hPmax.prop
  have hP_ne_top : P ≠ ⊤ := fun htop ↦
    Set.disjoint_left.mp hP_prop.2.2 (htop ▸ Submodule.mem_top : (1 : R) ∈ P) M.one_mem
  refine ⟨P, hPA, ⟨hP_ne_top, fun {a b} hab ↦ ?_⟩, hP_prop.2.1, hP_prop.2.2⟩
  by_contra! hnot
  rcases hnot with ⟨haP, hbP⟩
  have hit : ∀ x : R, x ∉ P → ∃ m : R, m ∈ (P ⊔ span {x}).zClosure ∧ m ∈ M := fun x hxP ↦ by
    by_contra hdisj_x
    have hmem_F : (P ⊔ span {x}).zClosure ∈ ℱ :=
      ⟨hPA.trans (le_sup_left.trans (le_zClosure _)), zClosure_isZIdeal _,
        Set.disjoint_left.mpr fun m hmZ hmM ↦ hdisj_x ⟨m, hmZ, hmM⟩⟩
    have hlt : P < (P ⊔ span {x}).zClosure := lt_of_le_of_ne
      (le_sup_left.trans (le_zClosure _)) fun heq ↦
        hxP (heq ▸ le_zClosure _ (mem_sup_right (subset_span (Set.mem_singleton x))))
    exact absurd (hPmax.eq_of_le hmem_F hlt.le) hlt.ne
  obtain ⟨m₁, hm₁Z, hm₁M⟩ := hit a haP
  obtain ⟨m₂, hm₂Z, hm₂M⟩ := hit b hbP
  have hprod_le : (P ⊔ span {a}) * (P ⊔ span {b}) ≤ P := by
    rw [sup_mul, mul_sup, mul_sup]
    refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_left)
      (sup_le Ideal.mul_le_right ?_)
    rw [span_singleton_mul_span_singleton, span_le]
    exact Set.singleton_subset_iff.mpr hab
  have hm_P : m₁ * m₂ ∈ P := by
    have hcl := zClosure_mul_zClosure_le (P ⊔ span {a}) (P ⊔ span {b}) (mul_mem_mul hm₁Z hm₂Z)
    exact ((zClosure_le_iff hP_prop.2.1).mpr hprod_le) hcl
  exact Set.disjoint_left.mp hP_prop.2.2 hm_P (M.mul_mem hm₁M hm₂M)

/-- The *$z$-radical* $\sqrt[z]{A} := \bigcap \{ P \in \mathrm{Spec}_z(R) \mid A \subseteq P \}$
of an ideal `A : Ideal R`, the intersection of all $z$-prime ideals containing `A`. -/
@[expose]
def zRadical (A : Ideal R) : Ideal R :=
  sInf {P : Ideal R | P.IsZPrime ∧ A ≤ P}

/-- Definitional unfolding of `Ideal.zRadical`. -/
lemma zRadical_def (A : Ideal R) :
    A.zRadical = sInf {P : Ideal R | P.IsZPrime ∧ A ≤ P} := rfl

/-- Membership characterization for `Ideal.zRadical`. -/
@[grind =]
theorem mem_zRadical_iff {A : Ideal R} {x : R} :
    x ∈ A.zRadical ↔ ∀ ⦃P : Ideal R⦄, P.IsZPrime → A ≤ P → x ∈ P := by
  simp only [zRadical_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- The $z$-radical of `⊤` is `⊤`. -/
@[simp]
theorem zRadical_top : (⊤ : Ideal R).zRadical = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_zRadical_iff.mpr fun _ hP htop ↦
    (hP.ne_top (top_unique htop)).elim

/-- An ideal `A : Ideal R` is a *$z$-radical ideal* if `A.zRadical = A`. -/
@[expose]
def IsZRadical (A : Ideal R) : Prop :=
  A.zRadical = A

/-- Definitional unfolding of `Ideal.IsZRadical`. -/
lemma isZRadical_def (A : Ideal R) : A.IsZRadical ↔ A.zRadical = A := Iff.rfl

/-- Equivalence characterization of `Ideal.IsZRadical`. -/
@[grind =]
theorem isZRadical_iff {A : Ideal R} : A.IsZRadical ↔ A.zRadical = A := Iff.rfl

end IdealClasses

end Ideal

/-! ### 4. Semiring-Equivalence Transport -/

section RingEquivTransfer

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

private lemma map_symm_map (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).map (e.symm : S →+* R) = I :=
  Ideal.map_of_equiv e

private lemma map_map_symm (e : R ≃+* S) (J : Ideal S) :
    (J.map (e.symm : S →+* R)).map (e : R →+* S) = J := by
  rw [Ideal.map_map, ← RingEquiv.toRingHom_eq_coe, ← RingEquiv.toRingHom_eq_coe,
    RingEquiv.toRingHom_comp_symm_toRingHom, Ideal.map_id]

private lemma map_le_iff_le_map_symm (e : R ≃+* S) {I : Ideal R} {J : Ideal S} :
    I.map (e : R →+* S) ≤ J ↔ I ≤ J.map (e.symm : S →+* R) :=
  ⟨fun h ↦ map_symm_map e I ▸ Ideal.map_mono (f := (e.symm : S →+* R)) h,
    fun h ↦ map_map_symm e J ▸ Ideal.map_mono (f := (e : R →+* S)) h⟩

private lemma map_injective (e : R ≃+* S) : Function.Injective (Ideal.map (e : R →+* S)) :=
  fun _ _ h ↦ by simpa only [map_symm_map] using congrArg (Ideal.map (e.symm : S →+* R)) h

private lemma map_inf_equiv (e : R ≃+* S) (A B : Ideal R) :
    (A ⊓ B).map (e : R →+* S) = A.map (e : R →+* S) ⊓ B.map (e : R →+* S) := by
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)) ?_
  have h1 : (A.map (e : R →+* S) ⊓ B.map (e : R →+* S)).map (e.symm : S →+* R) ≤ A :=
    (Ideal.map_mono (f := (e.symm : S →+* R)) inf_le_left).trans_eq (map_symm_map e A)
  have h2 : (A.map (e : R →+* S) ⊓ B.map (e : R →+* S)).map (e.symm : S →+* R) ≤ B :=
    (Ideal.map_mono (f := (e.symm : S →+* R)) inf_le_right).trans_eq (map_symm_map e B)
  simpa only [map_map_symm] using Ideal.map_mono (f := (e : R →+* S)) (le_inf h1 h2)

private lemma map_ne_top_ringEquiv_iff (e : R ≃+* S) {I : Ideal R} :
    I.map (e : R →+* S) ≠ ⊤ ↔ I ≠ ⊤ :=
  not_congr
    ⟨fun h ↦ map_injective e (h.trans (Ideal.map_top _).symm),
      fun h ↦ h ▸ Ideal.map_top _⟩

private lemma map_zClosure_le (e : R ≃+* S) (A : Ideal R) :
    (A.map (e : R →+* S)).zClosure ≤ A.zClosure.map (e : R →+* S) :=
  sInf_le ⟨(RingEquiv.isZIdeal_map_iff e).mpr (Ideal.zClosure_isZIdeal A),
    Ideal.map_mono (Ideal.le_zClosure A)⟩

/-- Semiring equivalences commute with $z$-closure:
`(A.zClosure).map (e : R →+* S) = (A.map (e : R →+* S)).zClosure`. -/
theorem RingEquiv.map_zClosure (e : R ≃+* S) (A : Ideal R) :
    A.zClosure.map (e : R →+* S) = (A.map (e : R →+* S)).zClosure := by
  refine le_antisymm ?_ (map_zClosure_le e A)
  rw [map_le_iff_le_map_symm]
  calc
    A.zClosure = ((A.map (e : R →+* S)).map (e.symm : S →+* R)).zClosure := by
      rw [map_symm_map]
    _ ≤ ((A.map (e : R →+* S)).zClosure).map (e.symm : S →+* R) :=
      map_zClosure_le e.symm (A.map (e : R →+* S))

/-- Semiring equivalences commute with basic $z$-ideals:
`(Ideal.maximalIdealInter a).map (e : R →+* S) = Ideal.maximalIdealInter (e a)`. -/
theorem RingEquiv.map_maximalIdealInter (e : R ≃+* S) (a : R) :
    (Ideal.maximalIdealInter a).map (e : R →+* S) = Ideal.maximalIdealInter (e a) := by
  rw [Ideal.maximalIdealInter_eq_zClosure_span, RingEquiv.map_zClosure, Ideal.map_span,
    Set.image_singleton]
  exact (Ideal.maximalIdealInter_eq_zClosure_span (e a)).symm

/-- Semiring equivalences preserve the bzi-semiring property. -/
theorem RingEquiv.isBZISemiring_iff (e : R ≃+* S) :
    Ring.IsBZISemiring R ↔ Ring.IsBZISemiring S := by
  simp only [Ring.isBZISemiring_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have hx := congrArg (Ideal.map (e : R →+* S)) (h (e.symm y))
    rwa [Ideal.map_pow, RingEquiv.map_maximalIdealInter, e.apply_symm_apply] at hx
  · have hy := congrArg (Ideal.map (e.symm : S →+* R)) (h (e x))
    rwa [Ideal.map_pow, RingEquiv.map_maximalIdealInter, e.symm_apply_apply] at hy

private lemma isZMaximal_map_of_isZMaximal (e : R ≃+* S) {I : Ideal R} (hI : I.IsZMaximal) :
    (I.map (e : R →+* S)).IsZMaximal := by
  refine ⟨(RingEquiv.isZIdeal_map_iff e).mpr hI.isZIdeal,
    (map_ne_top_ringEquiv_iff e).mpr hI.ne_top, fun J hJ hJne hIJ ↦ ?_⟩
  have heq : I = J.map (e.symm : S →+* R) :=
    hI.eq_of_le ((RingEquiv.isZIdeal_map_iff e.symm).mpr hJ)
      ((map_ne_top_ringEquiv_iff e.symm).mpr hJne) ((map_le_iff_le_map_symm e).mp hIJ)
  rw [heq, map_map_symm]

/-- Semiring equivalences preserve $z$-maximal ideals. -/
theorem RingEquiv.isZMaximal_map_iff (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsZMaximal ↔ I.IsZMaximal :=
  ⟨fun h ↦ map_symm_map e I ▸ isZMaximal_map_of_isZMaximal e.symm h,
    isZMaximal_map_of_isZMaximal e⟩

private lemma isZSemiprime_map_of_isZSemiprime (e : R ≃+* S) {P : Ideal R}
    (hP : P.IsZSemiprime) : (P.map (e : R →+* S)).IsZSemiprime := by
  refine ⟨(RingEquiv.isZIdeal_map_iff e).mpr hP.isZIdeal,
    (map_ne_top_ringEquiv_iff e).mpr hP.ne_top, fun A hA hsq ↦ ?_⟩
  have hsq' : (A.map (e.symm : S →+* R)) ^ 2 ≤ P := by
    rw [← Ideal.map_pow]
    exact (Ideal.map_mono (f := (e.symm : S →+* R)) hsq).trans_eq (map_symm_map e P)
  exact map_map_symm e A ▸ Ideal.map_mono (f := (e : R →+* S))
    (hP.le_of_sq_le ((RingEquiv.isZIdeal_map_iff e.symm).mpr hA) hsq')

/-- Semiring equivalences preserve $z$-semiprime ideals. -/
theorem RingEquiv.isZSemiprime_map_iff (e : R ≃+* S) {P : Ideal R} :
    (P.map (e : R →+* S)).IsZSemiprime ↔ P.IsZSemiprime :=
  ⟨fun h ↦ map_symm_map e P ▸ isZSemiprime_map_of_isZSemiprime e.symm h,
    isZSemiprime_map_of_isZSemiprime e⟩

private lemma isZPrime_map_of_isZPrime (e : R ≃+* S) {P : Ideal R} (hP : P.IsZPrime) :
    (P.map (e : R →+* S)).IsZPrime := by
  refine ⟨(RingEquiv.isZIdeal_map_iff e).mpr hP.isZIdeal,
    (map_ne_top_ringEquiv_iff e).mpr hP.ne_top, fun A B hA hB hAB ↦ ?_⟩
  have hAB' : A.map (e.symm : S →+* R) * B.map (e.symm : S →+* R) ≤ P := by
    rw [← Ideal.map_mul]
    exact (Ideal.map_mono (f := (e.symm : S →+* R)) hAB).trans_eq (map_symm_map e P)
  exact (hP.mul_le ((RingEquiv.isZIdeal_map_iff e.symm).mpr hA)
    ((RingEquiv.isZIdeal_map_iff e.symm).mpr hB) hAB').imp
    (fun h ↦ map_map_symm e A ▸ Ideal.map_mono (f := (e : R →+* S)) h)
    (fun h ↦ map_map_symm e B ▸ Ideal.map_mono (f := (e : R →+* S)) h)

/-- Semiring equivalences preserve $z$-prime ideals. -/
theorem RingEquiv.isZPrime_map_iff (e : R ≃+* S) {P : Ideal R} :
    (P.map (e : R →+* S)).IsZPrime ↔ P.IsZPrime :=
  ⟨fun h ↦ map_symm_map e P ▸ isZPrime_map_of_isZPrime e.symm h,
    isZPrime_map_of_isZPrime e⟩

private lemma isStronglyIrreducible_map_of_isStronglyIrreducible (e : R ≃+* S) {P : Ideal R}
    (hP : P.IsStronglyIrreducible) : (P.map (e : R →+* S)).IsStronglyIrreducible := by
  refine ⟨(map_ne_top_ringEquiv_iff e).mpr hP.ne_top, fun A B hAB ↦ ?_⟩
  have hAB' : A.map (e.symm : S →+* R) ⊓ B.map (e.symm : S →+* R) ≤ P := by
    rw [← map_inf_equiv]
    exact (Ideal.map_mono (f := (e.symm : S →+* R)) hAB).trans_eq (map_symm_map e P)
  exact (hP.inf_le hAB').imp
    (fun h ↦ map_map_symm e A ▸ Ideal.map_mono (f := (e : R →+* S)) h)
    (fun h ↦ map_map_symm e B ▸ Ideal.map_mono (f := (e : R →+* S)) h)

/-- Semiring equivalences preserve strongly irreducible ideals. -/
theorem RingEquiv.isStronglyIrreducible_map_iff (e : R ≃+* S) {P : Ideal R} :
    (P.map (e : R →+* S)).IsStronglyIrreducible ↔ P.IsStronglyIrreducible :=
  ⟨fun h ↦ map_symm_map e P ▸ isStronglyIrreducible_map_of_isStronglyIrreducible e.symm h,
    isStronglyIrreducible_map_of_isStronglyIrreducible e⟩

private lemma isZStronglyIrreducible_map_of_isZStronglyIrreducible (e : R ≃+* S) {P : Ideal R}
    (hP : P.IsZStronglyIrreducible) : (P.map (e : R →+* S)).IsZStronglyIrreducible := by
  refine ⟨(RingEquiv.isZIdeal_map_iff e).mpr hP.isZIdeal,
    (map_ne_top_ringEquiv_iff e).mpr hP.ne_top, fun A B hA hB hAB ↦ ?_⟩
  have hAB' : A.map (e.symm : S →+* R) ⊓ B.map (e.symm : S →+* R) ≤ P := by
    rw [← map_inf_equiv]
    exact (Ideal.map_mono (f := (e.symm : S →+* R)) hAB).trans_eq (map_symm_map e P)
  exact (hP.inf_le ((RingEquiv.isZIdeal_map_iff e.symm).mpr hA)
    ((RingEquiv.isZIdeal_map_iff e.symm).mpr hB) hAB').imp
    (fun h ↦ map_map_symm e A ▸ Ideal.map_mono (f := (e : R →+* S)) h)
    (fun h ↦ map_map_symm e B ▸ Ideal.map_mono (f := (e : R →+* S)) h)

/-- Semiring equivalences preserve $z$-strongly irreducible ideals. -/
theorem RingEquiv.isZStronglyIrreducible_map_iff (e : R ≃+* S) {P : Ideal R} :
    (P.map (e : R →+* S)).IsZStronglyIrreducible ↔ P.IsZStronglyIrreducible :=
  ⟨fun h ↦ map_symm_map e P ▸ isZStronglyIrreducible_map_of_isZStronglyIrreducible e.symm h,
    isZStronglyIrreducible_map_of_isZStronglyIrreducible e⟩

private lemma map_zRadical_le (e : R ≃+* S) (A : Ideal R) :
    A.zRadical.map (e : R →+* S) ≤ (A.map (e : R →+* S)).zRadical := by
  rw [Ideal.zRadical_def]
  refine le_sInf fun P ⟨hP, hAP⟩ ↦ ?_
  rw [map_le_iff_le_map_symm]
  exact sInf_le ⟨(RingEquiv.isZPrime_map_iff e.symm).mpr hP, (map_le_iff_le_map_symm e).mp hAP⟩

/-- Semiring equivalences commute with the $z$-radical operator:
`A.zRadical.map (e : R →+* S) = (A.map (e : R →+* S)).zRadical`. -/
theorem RingEquiv.map_zRadical (e : R ≃+* S) (A : Ideal R) :
    A.zRadical.map (e : R →+* S) = (A.map (e : R →+* S)).zRadical := by
  refine le_antisymm (map_zRadical_le e A) ?_
  have hback := Ideal.map_mono (f := (e : R →+* S)) (map_zRadical_le e.symm (A.map (e : R →+* S)))
  rwa [map_map_symm, map_symm_map] at hback

/-- Semiring equivalences preserve $z$-radical ideals. -/
theorem RingEquiv.isZRadical_map_iff (e : R ≃+* S) {A : Ideal R} :
    (A.map (e : R →+* S)).IsZRadical ↔ A.IsZRadical := by
  simp only [Ideal.isZRadical_iff, ← RingEquiv.map_zRadical]
  exact (map_injective e).eq_iff

end RingEquivTransfer
