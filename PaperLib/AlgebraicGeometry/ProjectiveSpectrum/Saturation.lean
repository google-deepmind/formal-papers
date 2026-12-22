module

public import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.Topology.Sober
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Irrelevant Saturation, the Projective Nullstellensatz, and Quasi-Sobriety

This module develops irrelevant colon ideals, irrelevant saturations, saturated homogeneous ideals,
the unconditional strong and weak projective Nullstellensätze, the order anti-isomorphism between
Zariski closed subsets of `ProjectiveSpectrum 𝒜` and radical saturated homogeneous ideals, the
irreducibility criterion for projective zero loci, `T₀` separation and quasi-sobriety of
`ProjectiveSpectrum 𝒜` at full universe-polymorphic generality, and separation witnesses on `ℚ[X]`
and `ℚ[X] ⧸ Ideal.span {X ^ 2}`.

## Main declarations

* `Ideal.IsHomogeneous.pow`, `Ideal.IsHomogeneous.colon`, `HomogeneousIdeal.instCommMonoid`
* `HomogeneousIdeal.irrelevantColon`, `HomogeneousIdeal.irrelevantSaturation`,
  `HomogeneousIdeal.IsSaturated`, `HomogeneousIdeal.isSaturated_tfae`
* `HomogeneousIdeal.isRadical_irrelevantColon`, `HomogeneousIdeal.isSaturated_irrelevantColon`,
  `HomogeneousIdeal.isSaturated_irrelevantSaturation_of_fg`,
  `HomogeneousIdeal.not_irrelevant_le_iff_isSaturated`
* `ProjectiveSpectrum.vanishingIdeal_zeroLocus_eq_irrelevantColon_radical`,
  `ProjectiveSpectrum.vanishingIdeal_zeroLocus_eq_irrelevantSaturation_radical`,
  `ProjectiveSpectrum.zeroLocus_eq_empty_iff`, `ProjectiveSpectrum.zeroLocus_eq_empty_iff_of_fg`,
  `ProjectiveSpectrum.isEmpty_iff_irrelevant_le_radical_bot`,
  `ProjectiveSpectrum.isEmpty_iff_forall_isNilpotent`
* `ProjectiveSpectrum.closedsOrderIso`, `ProjectiveSpectrum.isIrreducible_zeroLocus_iff`,
  `ProjectiveSpectrum.isIrreducible_iff_isPrime_vanishingIdeal`,
  `ProjectiveSpectrum.instT0Space`, `ProjectiveSpectrum.instQuasiSober`
* `Polynomial.homogeneousSubmodule`, `Polynomial.instGradedAlgebraHomogeneousSubmodule`,
  `Polynomial.spanXSqHomogeneousIdeal`
-/

@[expose] public section

open DirectSum Polynomial SetLike TopologicalSpace

/-! ### 1. Homogeneity of ideal powers, colon ideals, irrelevant saturation, and `IsSaturated` -/

namespace HomogeneousIdeal
section Monoid

variable {ι σ A : Type*} [CommSemiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Multiplicative identity `1 = ⊤` on homogeneous ideals of a graded commutative semiring. -/
instance instOne : One (HomogeneousIdeal 𝒜) := ⟨⊤⟩

@[simp, grind =] theorem toIdeal_one : (1 : HomogeneousIdeal 𝒜).toIdeal = 1 := Ideal.one_eq_top.symm

@[simp, grind =] theorem one_eq_top : (1 : HomogeneousIdeal 𝒜) = ⊤ := rfl

/-- Homogeneous ideals of a graded commutative semiring form a commutative monoid under ideal
multiplication with unit `1 = ⊤`. -/
instance instCommMonoid : CommMonoid (HomogeneousIdeal 𝒜) :=
  Function.Injective.commMonoid toIdeal toIdeal_injective toIdeal_one toIdeal_mul toIdeal_pow

end Monoid

section IrrelevantSaturationSemiring

variable {A σ : Type*} [CommSemiring A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- For every homogeneous ideal `I` of an `ℕ`-graded commutative semiring, the colon ideal
`(I :_A A_+)` by the irrelevant ideal is homogeneous. -/
theorem isHomogeneous_colon_irrelevant (I : HomogeneousIdeal 𝒜) :
    Ideal.IsHomogeneous 𝒜 (I.toIdeal.colon (irrelevant 𝒜).toIdeal) :=
  I.isHomogeneous.colon (irrelevant 𝒜).isHomogeneous

/-- For every homogeneous ideal `I` and `n : ℕ`, the colon ideal `(I :_A A_+^n)` by the `n`-th
power of the irrelevant ideal is homogeneous. -/
theorem isHomogeneous_colon_irrelevant_pow (I : HomogeneousIdeal 𝒜) (n : ℕ) :
    Ideal.IsHomogeneous 𝒜 (I.toIdeal.colon (((irrelevant 𝒜).toIdeal ^ n : Ideal A) : Set A)) :=
  I.isHomogeneous.colon ((irrelevant 𝒜).isHomogeneous.pow n)

/-- The *irrelevant colon* `(I :_A A_+)` of a homogeneous ideal `I` in an `ℕ`-graded commutative
semiring, consisting of all `x : A` such that `g * x ∈ I` for every `g ∈ irrelevant 𝒜`. -/
def irrelevantColon (I : HomogeneousIdeal 𝒜) : HomogeneousIdeal 𝒜 :=
  ⟨I.toIdeal.colon (irrelevant 𝒜).toIdeal, isHomogeneous_colon_irrelevant I⟩

theorem irrelevantColon_def (I : HomogeneousIdeal 𝒜) :
    I.irrelevantColon =
      ⟨I.toIdeal.colon (irrelevant 𝒜).toIdeal, isHomogeneous_colon_irrelevant I⟩ := rfl

@[simp, grind =] theorem toIdeal_irrelevantColon (I : HomogeneousIdeal 𝒜) :
    I.irrelevantColon.toIdeal = I.toIdeal.colon (irrelevant 𝒜).toIdeal := rfl

@[simp, grind =] theorem mem_irrelevantColon_iff {I : HomogeneousIdeal 𝒜} {x : A} :
    x ∈ I.irrelevantColon ↔ ∀ g ∈ irrelevant 𝒜, g * x ∈ I := by
  change x ∈ I.toIdeal.colon (irrelevant 𝒜).toIdeal ↔ _
  simp only [Submodule.mem_colon, SetLike.mem_coe, mem_iff, smul_eq_mul, mul_comm]

/-- Every homogeneous ideal is contained in its irrelevant colon `(I :_A A_+)`. -/
theorem le_irrelevantColon (I : HomogeneousIdeal 𝒜) : I ≤ I.irrelevantColon := Ideal.le_colon

/-- `HomogeneousIdeal.irrelevantColon` is monotone with respect to ideal inclusion. -/
theorem irrelevantColon_mono {I J : HomogeneousIdeal 𝒜} (h : I ≤ J) :
    I.irrelevantColon ≤ J.irrelevantColon :=
  Submodule.colon_mono h Set.Subset.rfl

@[simp, grind =] theorem irrelevantColon_top : (⊤ : HomogeneousIdeal 𝒜).irrelevantColon = ⊤ :=
  ext Submodule.top_colon

@[simp, grind =] theorem irrelevantColon_irrelevant : (irrelevant 𝒜).irrelevantColon = ⊤ :=
  ext (Submodule.colon_eq_top_iff_subset.mpr Set.Subset.rfl)

@[simp, grind =] theorem irrelevantColon_inf (I J : HomogeneousIdeal 𝒜) :
    (I ⊓ J).irrelevantColon = I.irrelevantColon ⊓ J.irrelevantColon := ext Submodule.inf_colon

@[simp, grind =] theorem mem_irrelevantSaturation_iff {I : HomogeneousIdeal 𝒜} {x : A} :
    x ∈ I.irrelevantSaturation ↔
      ∃ n : ℕ, ∀ g ∈ (irrelevant 𝒜 ^ n : HomogeneousIdeal 𝒜), g * x ∈ I := by
  rw [irrelevantSaturation_def, mem_saturation_iff]
  simp only [mem_colon_iff, mul_comm]

/-- The single-step irrelevant colon `(I :_A A_+)` is contained in `I.irrelevantSaturation`. -/
theorem irrelevantColon_le_irrelevantSaturation (I : HomogeneousIdeal 𝒜) :
    I.irrelevantColon ≤ I.irrelevantSaturation := fun _ hx ↦
  mem_irrelevantSaturation_iff.mpr ⟨1, fun g hg ↦
    mem_irrelevantColon_iff.mp hx g (pow_one (irrelevant 𝒜) ▸ hg)⟩

/-- `HomogeneousIdeal.irrelevantSaturation` is monotone with respect to ideal inclusion. -/
theorem irrelevantSaturation_mono {I J : HomogeneousIdeal 𝒜} (h : I ≤ J) :
    I.irrelevantSaturation ≤ J.irrelevantSaturation := fun _ hx ↦
  let ⟨n, hn⟩ := mem_irrelevantSaturation_iff.mp hx
  mem_irrelevantSaturation_iff.mpr ⟨n, fun g hg ↦ h (hn g hg)⟩

@[simp, grind =] theorem irrelevantSaturation_top :
    (⊤ : HomogeneousIdeal 𝒜).irrelevantSaturation = ⊤ :=
  top_unique (le_irrelevantSaturation ⊤)

/-- A homogeneous ideal `I` of an `ℕ`-graded commutative semiring is *saturated* (with respect to
the irrelevant ideal `A_+`) if `g * x ∈ I` for all `g ∈ irrelevant 𝒜` implies `x ∈ I`. -/
def IsSaturated (I : HomogeneousIdeal 𝒜) : Prop :=
  ∀ ⦃x : A⦄, (∀ g ∈ irrelevant 𝒜, g * x ∈ I) → x ∈ I

theorem isSaturated_def {I : HomogeneousIdeal 𝒜} :
    I.IsSaturated ↔ ∀ ⦃x : A⦄, (∀ g ∈ irrelevant 𝒜, g * x ∈ I) → x ∈ I := Iff.rfl

@[simp, grind =] theorem isSaturated_iff {I : HomogeneousIdeal 𝒜} :
    I.IsSaturated ↔ ∀ x : A, (∀ g ∈ irrelevant 𝒜, g * x ∈ I) → x ∈ I := Iff.rfl

/-- The top homogeneous ideal `⊤` is saturated. -/
theorem isSaturated_top : (⊤ : HomogeneousIdeal 𝒜).IsSaturated := fun _ _ ↦ Submodule.mem_top

/-! ### 2. Structural properties of irrelevant saturation and relevant primes -/

/-- A homogeneous ideal is saturated if and only if `(I :_A A_+) = I`. -/
theorem isSaturated_iff_irrelevantColon_eq_self {I : HomogeneousIdeal 𝒜} :
    I.IsSaturated ↔ I.irrelevantColon = I := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ h (mem_irrelevantColon_iff.mp hx))
    (le_irrelevantColon I), fun h x hx ↦ ?_⟩
  rw [← h, mem_irrelevantColon_iff]
  exact hx

/-- A homogeneous ideal is saturated if and only if `I.irrelevantSaturation = I`. -/
theorem isSaturated_iff_irrelevantSaturation_eq_self {I : HomogeneousIdeal 𝒜} :
    I.IsSaturated ↔ I.irrelevantSaturation = I := by
  rw [isSaturated_iff_irrelevantColon_eq_self]
  refine ⟨fun h ↦ le_antisymm ?_ (le_irrelevantSaturation I), fun h ↦
    le_antisymm ((irrelevantColon_le_irrelevantSaturation I).trans h.le) (le_irrelevantColon I)⟩
  rw [irrelevantSaturation_def, saturation_eq_iSup]
  refine iSup_le fun n ↦ ?_
  induction n with
  | zero => rw [pow_zero, colon_top]
  | succ n ih =>
    rw [pow_succ, colon_mul]
    exact (Submodule.colon_mono ih (Set.Subset.refl ((irrelevant 𝒜).toIdeal : Set A))).trans_eq
      (congrArg toIdeal h)

/-- `(I :_A A_+) = I` holds if and only if `I.irrelevantSaturation = I`. -/
theorem irrelevantColon_eq_self_iff_irrelevantSaturation_eq_self {I : HomogeneousIdeal 𝒜} :
    I.irrelevantColon = I ↔ I.irrelevantSaturation = I :=
  isSaturated_iff_irrelevantColon_eq_self.symm.trans isSaturated_iff_irrelevantSaturation_eq_self

/-- Unconditional three-way equivalence characterizing saturated homogeneous ideals:
(1) `I.IsSaturated`; (2) `I.irrelevantColon = I`; (3) `I.irrelevantSaturation = I`. -/
theorem isSaturated_tfae (I : HomogeneousIdeal 𝒜) :
    List.TFAE [I.IsSaturated, I.irrelevantColon = I, I.irrelevantSaturation = I] := by
  tfae_have 1 ↔ 2 := isSaturated_iff_irrelevantColon_eq_self
  tfae_have 1 ↔ 3 := isSaturated_iff_irrelevantSaturation_eq_self
  tfae_finish

/-- Whenever `J` is a radical homogeneous ideal, its irrelevant colon `(J :_A A_+)` is also a
radical ideal. -/
theorem isRadical_irrelevantColon {J : HomogeneousIdeal 𝒜} (hJ : J.toIdeal.IsRadical) :
    J.irrelevantColon.toIdeal.IsRadical := by
  rintro x ⟨k, hk⟩
  rw [mem_iff, mem_irrelevantColon_iff] at hk ⊢
  intro g hg
  rcases k with _ | k
  · rw [_root_.pow_zero] at hk
    simpa [mul_one] using J.toIdeal.mul_mem_right x (hk g hg)
  · refine hJ ⟨k + 1, ?_⟩
    have hmem : g * x ^ (k + 1) ∈ J.toIdeal := hk g hg
    have heq : (g * x) ^ (k + 1) = g ^ k * (g * x ^ (k + 1)) := by ring
    exact heq ▸ J.toIdeal.mul_mem_left (g ^ k) hmem

/-- Whenever `J` is a radical homogeneous ideal, its irrelevant colon `(J :_A A_+)` is
unconditionally saturated (requiring no finite-generation assumption on `A_+`). -/
theorem isSaturated_irrelevantColon {J : HomogeneousIdeal 𝒜} (hJ : J.toIdeal.IsRadical) :
    J.irrelevantColon.IsSaturated := by
  intro x hx
  rw [mem_irrelevantColon_iff]
  intro g hg
  have h2 : g * (g * x) ∈ J := mem_irrelevantColon_iff.mp (hx g hg) g hg
  have heq : (g * x) ^ 2 = x * (g * (g * x)) := by ring
  exact hJ ⟨2, heq ▸ J.toIdeal.mul_mem_left x h2⟩

/-- For a radical homogeneous ideal `J`, the irrelevant saturation of `J.irrelevantColon` equals
`J.irrelevantColon`. -/
theorem irrelevantSaturation_irrelevantColon_of_isRadical {J : HomogeneousIdeal 𝒜}
    (hJ : J.toIdeal.IsRadical) :
    J.irrelevantColon.irrelevantSaturation = J.irrelevantColon :=
  isSaturated_iff_irrelevantSaturation_eq_self.mp (isSaturated_irrelevantColon hJ)

/-- For a radical homogeneous ideal `J`, the full irrelevant saturation `J.irrelevantSaturation`
already stabilizes at the single-step colon `J.irrelevantColon`. -/
theorem irrelevantSaturation_eq_irrelevantColon_of_isRadical {J : HomogeneousIdeal 𝒜}
    (hJ : J.toIdeal.IsRadical) :
    J.irrelevantSaturation = J.irrelevantColon :=
  le_antisymm
    ((irrelevantSaturation_mono (le_irrelevantColon J)).trans_eq
      (irrelevantSaturation_irrelevantColon_of_isRadical hJ))
    (irrelevantColon_le_irrelevantSaturation J)

/-- When the irrelevant ideal `A_+` is finitely generated as an ideal of `A`, the irrelevant
saturation `I.irrelevantSaturation` of every homogeneous ideal `I` is saturated. -/
theorem isSaturated_irrelevantSaturation_of_fg (hfg : (irrelevant 𝒜).toIdeal.FG)
    (I : HomogeneousIdeal 𝒜) : I.irrelevantSaturation.IsSaturated :=
  isSaturated_iff_irrelevantSaturation_eq_self.mpr (I.irrelevantSaturation_idem_of_fg hfg)

/-- A homogeneous prime ideal `P` is relevant (`¬ irrelevant 𝒜 ≤ P`) if and only if `P` is
saturated with respect to `irrelevant 𝒜`. -/
theorem not_irrelevant_le_iff_isSaturated {P : HomogeneousIdeal 𝒜} (hP : P.toIdeal.IsPrime) :
    ¬ irrelevant 𝒜 ≤ P ↔ P.IsSaturated := by
  refine ⟨fun hnot x hx ↦ ?_, fun hsat hle ↦ ?_⟩
  · have hex : ∃ g ∈ irrelevant 𝒜, g ∉ P := by by_contra! hle; exact hnot hle
    obtain ⟨g, hg, hgP⟩ := hex
    exact (hP.mem_or_mem (hx g hg)).resolve_left hgP
  · exact hP.ne_top (P.toIdeal.eq_top_iff_one.mpr (hsat fun g hg ↦ by simpa using hle hg))

/-- Conjunction form of the relevant-prime saturation equivalence: a homogeneous ideal is a
relevant prime if and only if it is prime and saturated. -/
theorem isPrime_and_not_irrelevant_le_iff {P : HomogeneousIdeal 𝒜} :
    P.toIdeal.IsPrime ∧ ¬ irrelevant 𝒜 ≤ P ↔ P.toIdeal.IsPrime ∧ P.IsSaturated :=
  and_congr_right fun hP ↦ not_irrelevant_le_iff_isSaturated hP

end IrrelevantSaturationSemiring

end HomogeneousIdeal

/-! ### 3. Unconditional Projective Nullstellensatz and emptiness criteria -/

namespace ProjectiveSpectrum

section Nullstellensatz

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- Every point `x : ProjectiveSpectrum 𝒜` has a saturated underlying homogeneous prime ideal. -/
theorem isSaturated_asHomogeneousIdeal (x : ProjectiveSpectrum 𝒜) :
    x.asHomogeneousIdeal.IsSaturated :=
  (HomogeneousIdeal.not_irrelevant_le_iff_isSaturated x.isPrime).mp x.not_irrelevant_le

/-- **Strong Projective Nullstellensatz (colon form)**: without any finiteness or Noetherian
hypotheses on `A`, the vanishing ideal of the projective zero locus `zeroLocus 𝒜 I` of a
homogeneous ideal `I` equals the irrelevant colon `I.radical.irrelevantColon` of its radical. -/
theorem vanishingIdeal_zeroLocus_eq_irrelevantColon_radical (I : HomogeneousIdeal 𝒜) :
    vanishingIdeal (zeroLocus 𝒜 (I : Set A)) = I.radical.irrelevantColon := by
  ext x
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_iff, mem_vanishingIdeal,
    HomogeneousIdeal.mem_irrelevantColon_iff]
  constructor
  · intro hx g hg
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.coe_radical]
    refine mem_radical_of_zeroLocus_subset I.isHomogeneous
      ((HomogeneousIdeal.irrelevant 𝒜).toIdeal.mul_mem_right x hg) fun p hp ↦ ?_
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_left g (hx p hp)
  · intro hx p hp
    have hrad : I.radical ≤ p.asHomogeneousIdeal :=
      toIdeal_le_toIdeal_iff.mp (p.isPrime.radical_le_iff.mpr hp)
    exact p.isSaturated_asHomogeneousIdeal fun g hg ↦ hrad (hx g hg)

/-- **Strong Projective Nullstellensatz (saturation form)**: for every homogeneous ideal `I`,
`vanishingIdeal (zeroLocus 𝒜 I)` coincides with the full irrelevant saturation
`I.radical.irrelevantSaturation`. -/
theorem vanishingIdeal_zeroLocus_eq_irrelevantSaturation_radical (I : HomogeneousIdeal 𝒜) :
    vanishingIdeal (zeroLocus 𝒜 (I : Set A)) = I.radical.irrelevantSaturation := by
  rw [vanishingIdeal_zeroLocus_eq_irrelevantColon_radical,
    HomogeneousIdeal.irrelevantSaturation_eq_irrelevantColon_of_isRadical
      I.toIdeal.radical_isRadical]

/-- For a homogeneous element `f ∈ 𝒜 d` of strictly positive degree `0 < d`, `f` vanishes across
`zeroLocus 𝒜 I` if and only if `f ∈ I.radical`. -/
theorem mem_vanishingIdeal_zeroLocus_iff_mem_radical_of_mem {I : HomogeneousIdeal 𝒜} {d : ℕ}
    (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    f ∈ vanishingIdeal (zeroLocus 𝒜 (I : Set A)) ↔ f ∈ I.radical := by
  rw [vanishingIdeal_zeroLocus_eq_irrelevantColon_radical,
    HomogeneousIdeal.mem_irrelevantColon_iff]
  refine ⟨fun h ↦ I.toIdeal.radical_isRadical ⟨2, ?_⟩,
    fun h g _ ↦ I.radical.toIdeal.mul_mem_left g h⟩
  rw [sq]
  exact h f (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf)

/-- Two homogeneous ideals `I` and `J` cut out the same projective zero locus if and only if their
radical irrelevant colons coincide. -/
theorem zeroLocus_eq_zeroLocus_iff_irrelevantColon_radical_eq {I J : HomogeneousIdeal 𝒜} :
    zeroLocus 𝒜 (I : Set A) = zeroLocus 𝒜 (J : Set A) ↔
      I.radical.irrelevantColon = J.radical.irrelevantColon := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← vanishingIdeal_zeroLocus_eq_irrelevantColon_radical,
      ← vanishingIdeal_zeroLocus_eq_irrelevantColon_radical, h]
  · rw [← (isClosed_zeroLocus 𝒜 (I : Set A)).closure_eq,
      ← (isClosed_zeroLocus 𝒜 (J : Set A)).closure_eq,
      ← zeroLocus_vanishingIdeal_eq_closure, ← zeroLocus_vanishingIdeal_eq_closure,
      vanishingIdeal_zeroLocus_eq_irrelevantColon_radical,
      vanishingIdeal_zeroLocus_eq_irrelevantColon_radical, h]

/-- Two homogeneous ideals `I` and `J` cut out the same projective zero locus if and only if their
radicals contain the exact same homogeneous elements in every strictly positive degree `d > 0`. -/
theorem zeroLocus_eq_zeroLocus_iff_forall_pos_mem_radical {I J : HomogeneousIdeal 𝒜} :
    zeroLocus 𝒜 (I : Set A) = zeroLocus 𝒜 (J : Set A) ↔
      ∀ ⦃d : ℕ⦄, 0 < d → ∀ ⦃f : A⦄, f ∈ 𝒜 d → (f ∈ I.radical ↔ f ∈ J.radical) := by
  rw [zeroLocus_eq_zeroLocus_iff_irrelevantColon_radical_eq]
  constructor
  · intro h d hd f hf
    rw [← mem_vanishingIdeal_zeroLocus_iff_mem_radical_of_mem hd hf,
      ← mem_vanishingIdeal_zeroLocus_iff_mem_radical_of_mem hd hf,
      vanishingIdeal_zeroLocus_eq_irrelevantColon_radical,
      vanishingIdeal_zeroLocus_eq_irrelevantColon_radical, h]
  · intro h
    apply HomogeneousIdeal.ext'
    intro i x hx
    simp only [HomogeneousIdeal.mem_irrelevantColon_iff]
    have hpos : ∀ {K L : HomogeneousIdeal 𝒜},
        (∀ ⦃d : ℕ⦄, 0 < d → ∀ ⦃f : A⦄, f ∈ 𝒜 d → f ∈ K.radical → f ∈ L.radical) →
        (∀ g ∈ HomogeneousIdeal.irrelevant 𝒜, g * x ∈ K.radical) →
        ∀ g ∈ HomogeneousIdeal.irrelevant 𝒜, g * x ∈ L.radical := by
      intro K L hKL hxK g hg
      classical
      rw [← DirectSum.sum_support_decompose 𝒜 g, Finset.sum_mul]
      refine L.radical.toIdeal.sum_mem fun m _ ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0
        have hg0 : (DirectSum.decompose 𝒜 g 0 : A) = 0 := hg
        rw [hg0, zero_mul]
        exact L.radical.toIdeal.zero_mem
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hgm : (DirectSum.decompose 𝒜 g m : A) ∈ HomogeneousIdeal.irrelevant 𝒜 :=
          HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hmpos (SetLike.coe_mem _)
        exact hKL (Nat.add_pos_left hmpos i) (SetLike.mul_mem_graded (SetLike.coe_mem _) hx)
          (hxK _ hgm)
    exact ⟨hpos fun _ hd _ hf hfI ↦ (h hd hf).mp hfI,
      hpos fun _ hd _ hf hfJ ↦ (h hd hf).mpr hfJ⟩

/-- **Weak Projective Nullstellensatz (unconditional)**: the projective zero locus `zeroLocus 𝒜 I`
of a homogeneous ideal `I` is empty if and only if `HomogeneousIdeal.irrelevant 𝒜 ≤ I.radical`. -/
theorem zeroLocus_eq_empty_iff (I : HomogeneousIdeal 𝒜) :
    zeroLocus 𝒜 (I : Set A) = ∅ ↔ HomogeneousIdeal.irrelevant 𝒜 ≤ I.radical := by
  have htop : zeroLocus 𝒜 (I : Set A) = ∅ ↔
      vanishingIdeal (zeroLocus 𝒜 (I : Set A)) = ⊤ :=
    ⟨fun h ↦ by rw [h, vanishingIdeal_univ], fun h ↦ by
      rw [← (isClosed_zeroLocus 𝒜 (I : Set A)).closure_eq, ← zeroLocus_vanishingIdeal_eq_closure,
        h, HomogeneousIdeal.coe_top, zeroLocus_univ]⟩
  rw [htop, vanishingIdeal_zeroLocus_eq_irrelevantColon_radical, ← HomogeneousIdeal.toIdeal_eq_top,
    HomogeneousIdeal.toIdeal_irrelevantColon, Submodule.colon_eq_top_iff_le]
  exact toIdeal_le_toIdeal_iff

/-- **Weak Projective Nullstellensatz (finitely generated irrelevant ideal)**: when `A_+` is
finitely generated as an ideal of `A`, `zeroLocus 𝒜 I = ∅` if and only if some power `A_+^n` is
contained in `I`. -/
theorem zeroLocus_eq_empty_iff_of_fg (hfg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG)
    (I : HomogeneousIdeal 𝒜) :
    zeroLocus 𝒜 (I : Set A) = ∅ ↔ ∃ n : ℕ, HomogeneousIdeal.irrelevant 𝒜 ^ n ≤ I := by
  rw [zeroLocus_eq_empty_iff]
  refine ⟨fun hle ↦ ?_, fun ⟨n, hn⟩ g hg ↦ ⟨n, hn (Ideal.pow_mem_pow hg n)⟩⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := I.toIdeal) hle hfg
  exact ⟨n, hn⟩

private lemma zeroLocus_bot_homogeneousIdeal :
    zeroLocus 𝒜 ((⊥ : HomogeneousIdeal 𝒜) : Set A) = Set.univ :=
  zeroLocus_bot 𝒜

/-- **Emptiness of `ProjectiveSpectrum 𝒜` (radical form)**: `ProjectiveSpectrum 𝒜` is empty if and
only if `HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜).radical`. -/
theorem isEmpty_iff_irrelevant_le_radical_bot :
    IsEmpty (ProjectiveSpectrum 𝒜) ↔
      HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜).radical := by
  rw [← Set.univ_eq_empty_iff, ← zeroLocus_bot_homogeneousIdeal, zeroLocus_eq_empty_iff]

/-- **Emptiness of `ProjectiveSpectrum 𝒜` (nilpotence form)**: `ProjectiveSpectrum 𝒜` is empty if
and only if every homogeneous element of `A` of strictly positive degree is nilpotent. -/
theorem isEmpty_iff_forall_isNilpotent :
    IsEmpty (ProjectiveSpectrum 𝒜) ↔
      ∀ ⦃d : ℕ⦄, 0 < d → ∀ ⦃f : A⦄, f ∈ 𝒜 d → IsNilpotent f := by
  rw [isEmpty_iff_irrelevant_le_radical_bot, HomogeneousIdeal.irrelevant_le]
  refine forall₂_congr fun d _ ↦ ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨n, hn⟩ : f ∈ (⊥ : Ideal A).radical := h hf
    exact ⟨n, Ideal.mem_bot.mp hn⟩
  · obtain ⟨n, hn⟩ := h hf
    exact ⟨n, Ideal.mem_bot.mpr hn⟩

/-- `ProjectiveSpectrum 𝒜` is nonempty iff `¬ irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜).radical`. -/
theorem nonempty_iff_not_irrelevant_le_radical_bot :
    Nonempty (ProjectiveSpectrum 𝒜) ↔
      ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜).radical := by
  rw [← not_isEmpty_iff, isEmpty_iff_irrelevant_le_radical_bot]

/-- Dual nonemptiness criterion in terms of homogeneous elements: `ProjectiveSpectrum 𝒜` is
nonempty if and only if there exists a non-nilpotent homogeneous element of positive degree. -/
theorem nonempty_iff_exists_not_isNilpotent :
    Nonempty (ProjectiveSpectrum 𝒜) ↔ ∃ d : ℕ, 0 < d ∧ ∃ f : A, f ∈ 𝒜 d ∧ ¬ IsNilpotent f := by
  rw [← not_isEmpty_iff, isEmpty_iff_forall_isNilpotent]; push Not; rfl

/-- When the irrelevant ideal `A_+` is finitely generated, `ProjectiveSpectrum 𝒜` is empty if and
only if `HomogeneousIdeal.irrelevant 𝒜 ^ n = ⊥` for some `n : ℕ`. -/
theorem isEmpty_iff_exists_irrelevant_pow_eq_bot_of_fg
    (hfg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG) :
    IsEmpty (ProjectiveSpectrum 𝒜) ↔ ∃ n : ℕ, HomogeneousIdeal.irrelevant 𝒜 ^ n = ⊥ := by
  rw [← Set.univ_eq_empty_iff, ← zeroLocus_bot_homogeneousIdeal, zeroLocus_eq_empty_iff_of_fg hfg]
  simp only [le_bot_iff]

/-- Dual nonemptiness criterion under finite generation of `A_+`: `ProjectiveSpectrum 𝒜` is
nonempty if and only if every natural power of `HomogeneousIdeal.irrelevant 𝒜` is nonzero. -/
theorem nonempty_iff_forall_irrelevant_pow_ne_bot_of_fg
    (hfg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG) :
    Nonempty (ProjectiveSpectrum 𝒜) ↔ ∀ n : ℕ, HomogeneousIdeal.irrelevant 𝒜 ^ n ≠ ⊥ := by
  rw [← not_isEmpty_iff, isEmpty_iff_exists_irrelevant_pow_eq_bot_of_fg hfg]; push Not; rfl

end Nullstellensatz

/-! ### 4. Closed-subset correspondence, irreducibility, and quasi-sobriety -/

section ClosedsAndSobriety

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- For every subset `t ⊆ ProjectiveSpectrum 𝒜`, the vanishing ideal `vanishingIdeal t` is a
radical homogeneous ideal. -/
theorem isRadical_vanishingIdeal (t : Set (ProjectiveSpectrum 𝒜)) :
    (vanishingIdeal t).toIdeal.IsRadical := by
  rintro x ⟨n, hn⟩
  rw [HomogeneousIdeal.mem_iff, mem_vanishingIdeal] at hn ⊢
  exact fun p hp ↦ p.isPrime.isRadical ⟨n, hn p hp⟩

/-- For every subset `t ⊆ ProjectiveSpectrum 𝒜`, the vanishing ideal `vanishingIdeal t` is
saturated with respect to `HomogeneousIdeal.irrelevant 𝒜`. -/
theorem isSaturated_vanishingIdeal (t : Set (ProjectiveSpectrum 𝒜)) :
    (vanishingIdeal t).IsSaturated := fun x hx ↦
  (mem_vanishingIdeal _ _).mpr fun p hp ↦
    p.isSaturated_asHomogeneousIdeal fun g hg ↦ (mem_vanishingIdeal t (g * x)).mp (hx g hg) p hp

variable (𝒜) in
/-- Explicit order isomorphism between the order dual `(Closeds (ProjectiveSpectrum 𝒜))ᵒᵈ` of
Zariski closed subsets of `ProjectiveSpectrum 𝒜` and the subtype of radical, saturated homogeneous
ideals of `A`, given by `Z ↦ vanishingIdeal Z` and `I ↦ zeroLocus 𝒜 I`. -/
def closedsOrderIso :
    (Closeds (ProjectiveSpectrum 𝒜))ᵒᵈ ≃o
      {I : HomogeneousIdeal 𝒜 // I.toIdeal.IsRadical ∧ I.IsSaturated} where
  toFun Z := ⟨vanishingIdeal ((OrderDual.ofDual Z : Closeds (ProjectiveSpectrum 𝒜)) :
      Set (ProjectiveSpectrum 𝒜)),
    isRadical_vanishingIdeal _, isSaturated_vanishingIdeal _⟩
  invFun I := OrderDual.toDual ⟨zeroLocus 𝒜 (I.val : Set A), isClosed_zeroLocus 𝒜 _⟩
  left_inv Z := OrderDual.ofDual.injective <| Closeds.ext <|
    (zeroLocus_vanishingIdeal_eq_closure 𝒜
      ((OrderDual.ofDual Z : Closeds (ProjectiveSpectrum 𝒜)) : Set (ProjectiveSpectrum 𝒜))).trans
      (OrderDual.ofDual Z).isClosed.closure_eq
  right_inv I := Subtype.ext <| by
    change vanishingIdeal (zeroLocus 𝒜 (I.val : Set A)) = I.val
    have hrad : I.val.radical = I.val := HomogeneousIdeal.ext I.property.1.radical
    rw [vanishingIdeal_zeroLocus_eq_irrelevantColon_radical, hrad]
    exact HomogeneousIdeal.isSaturated_iff_irrelevantColon_eq_self.mp I.property.2
  map_rel_iff' {Z₁ Z₂} := by
    change vanishingIdeal ((OrderDual.ofDual Z₁ : Closeds (ProjectiveSpectrum 𝒜)) :
        Set (ProjectiveSpectrum 𝒜)) ≤
      vanishingIdeal ((OrderDual.ofDual Z₂ : Closeds (ProjectiveSpectrum 𝒜)) :
        Set (ProjectiveSpectrum 𝒜)) ↔
      ((OrderDual.ofDual Z₂ : Closeds (ProjectiveSpectrum 𝒜)) : Set (ProjectiveSpectrum 𝒜)) ⊆
        ((OrderDual.ofDual Z₁ : Closeds (ProjectiveSpectrum 𝒜)) : Set (ProjectiveSpectrum 𝒜))
    refine ⟨fun h ↦ ?_, vanishingIdeal_anti_mono 𝒜⟩
    rw [← (OrderDual.ofDual Z₂).isClosed.closure_eq, ← (OrderDual.ofDual Z₁).isClosed.closure_eq,
      ← zeroLocus_vanishingIdeal_eq_closure, ← zeroLocus_vanishingIdeal_eq_closure]
    exact zeroLocus_anti_mono_homogeneousIdeal 𝒜 h

variable (𝒜) in
theorem closedsOrderIso_def :
    (∀ Z : (Closeds (ProjectiveSpectrum 𝒜))ᵒᵈ,
      (closedsOrderIso 𝒜 Z : HomogeneousIdeal 𝒜) =
        vanishingIdeal ((OrderDual.ofDual Z : Closeds (ProjectiveSpectrum 𝒜)) :
          Set (ProjectiveSpectrum 𝒜))) ∧
    (∀ I : {I : HomogeneousIdeal 𝒜 // I.toIdeal.IsRadical ∧ I.IsSaturated},
      ((OrderDual.ofDual ((closedsOrderIso 𝒜).symm I) : Closeds (ProjectiveSpectrum 𝒜)) :
        Set (ProjectiveSpectrum 𝒜)) = zeroLocus 𝒜 (I.val : Set A)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem coe_closedsOrderIso_apply (Z : (Closeds (ProjectiveSpectrum 𝒜))ᵒᵈ) :
    (closedsOrderIso 𝒜 Z : HomogeneousIdeal 𝒜) =
      vanishingIdeal ((OrderDual.ofDual Z : Closeds (ProjectiveSpectrum 𝒜)) :
        Set (ProjectiveSpectrum 𝒜)) := rfl

@[simp, grind =] theorem coe_ofDual_closedsOrderIso_symm_apply
    (I : {I : HomogeneousIdeal 𝒜 // I.toIdeal.IsRadical ∧ I.IsSaturated}) :
    ((OrderDual.ofDual ((closedsOrderIso 𝒜).symm I) : Closeds (ProjectiveSpectrum 𝒜)) :
      Set (ProjectiveSpectrum 𝒜)) = zeroLocus 𝒜 (I.val : Set A) := rfl

/-- For any homogeneous ideal `I`, the projective zero locus `zeroLocus 𝒜 I` is irreducible if and
only if its radical colon `I.radical.irrelevantColon` is a prime ideal of `A`. -/
theorem isIrreducible_zeroLocus_iff (I : HomogeneousIdeal 𝒜) :
    IsIrreducible (zeroLocus 𝒜 (I : Set A)) ↔ I.radical.irrelevantColon.toIdeal.IsPrime := by
  set J := I.radical.irrelevantColon
  have hJsat : J.IsSaturated :=
    HomogeneousIdeal.isSaturated_irrelevantColon I.toIdeal.radical_isRadical
  have hvan : vanishingIdeal (zeroLocus 𝒜 (I : Set A)) = J :=
    vanishingIdeal_zeroLocus_eq_irrelevantColon_radical I
  have hzJ : zeroLocus 𝒜 (J : Set A) = zeroLocus 𝒜 (I : Set A) := by
    rw [← hvan, zeroLocus_vanishingIdeal_eq_closure, (isClosed_zeroLocus 𝒜 _).closure_eq]
  constructor
  · rintro ⟨⟨p, hp⟩, hpre⟩
    rw [Ideal.IsHomogeneous.isPrime_iff J.isHomogeneous]
    refine ⟨fun htop ↦ ?_, fun {x y} _ _ hxy ↦ ?_⟩
    · rw [← hzJ, mem_zeroLocus] at hp
      have h1J : (1 : A) ∈ (J : Set A) := by
        change (1 : A) ∈ J.toIdeal; rw [htop]; exact Submodule.mem_top
      exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr (hp h1J))
    · have hsub : zeroLocus 𝒜 (I : Set A) ⊆ zeroLocus 𝒜 {x} ∪ zeroLocus 𝒜 {y} := by
        rw [← zeroLocus_singleton_mul, ← hzJ]
        exact zeroLocus_anti_mono 𝒜 (Set.singleton_subset_iff.mpr hxy)
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hpre _ _
        (isClosed_zeroLocus 𝒜 {x}) (isClosed_zeroLocus 𝒜 {y}) hsub with hx' | hy'
      · left; rw [HomogeneousIdeal.mem_iff, ← hvan, mem_vanishingIdeal]
        exact fun q hq ↦ hx' hq (Set.mem_singleton x)
      · right; rw [HomogeneousIdeal.mem_iff, ← hvan, mem_vanishingIdeal]
        exact fun q hq ↦ hy' hq (Set.mem_singleton y)
  · intro hprime
    let η : ProjectiveSpectrum 𝒜 :=
      ⟨J, hprime, (HomogeneousIdeal.not_irrelevant_le_iff_isSaturated hprime).mpr hJsat⟩
    have hgen : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = zeroLocus 𝒜 (I : Set A) := by
      rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_singleton, hzJ]
    exact hgen ▸ isIrreducible_singleton.closure

/-- A subset `Z ⊆ ProjectiveSpectrum 𝒜` is irreducible if and only if `vanishingIdeal Z` is a prime
ideal of `A` (in particular covering every Zariski closed subset `Z`). -/
theorem isIrreducible_iff_isPrime_vanishingIdeal {Z : Set (ProjectiveSpectrum 𝒜)} :
    IsIrreducible Z ↔ (vanishingIdeal Z).toIdeal.IsPrime := by
  have hrad : (vanishingIdeal Z).radical = vanishingIdeal Z :=
    HomogeneousIdeal.ext (isRadical_vanishingIdeal Z).radical
  rw [← isIrreducible_iff_closure, ← zeroLocus_vanishingIdeal_eq_closure,
    isIrreducible_zeroLocus_iff, hrad,
    HomogeneousIdeal.isSaturated_iff_irrelevantColon_eq_self.mp (isSaturated_vanishingIdeal Z)]

/-- `ProjectiveSpectrum 𝒜` is a `T₀` topological space. -/
instance instT0Space : T0Space (ProjectiveSpectrum 𝒜) where
  t0 x y hxy := by
    have hvan := congrArg vanishingIdeal (inseparable_iff_closure_eq.mp hxy)
    rw [vanishingIdeal_closure, vanishingIdeal_closure,
      vanishingIdeal_singleton, vanishingIdeal_singleton] at hvan
    exact ProjectiveSpectrum.ext hvan

/-- `ProjectiveSpectrum 𝒜` is a quasi-sober topological space at full universe-polymorphic
generality (`A σ : Type*`): every irreducible closed subset `Z` has generic point
`⟨vanishingIdeal Z, ...⟩`. -/
instance instQuasiSober : QuasiSober (ProjectiveSpectrum 𝒜) where
  sober {Z} hZ_irr hZ_closed := by
    have hprime := isIrreducible_iff_isPrime_vanishingIdeal.mp hZ_irr
    refine ⟨⟨vanishingIdeal Z, hprime,
      (HomogeneousIdeal.not_irrelevant_le_iff_isSaturated hprime).mpr
        (isSaturated_vanishingIdeal Z)⟩, ?_⟩
    rw [IsGenericPoint, ← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_singleton,
      zeroLocus_vanishingIdeal_eq_closure, hZ_closed.closure_eq]

/-- Any generic point `η` of `Z ⊆ ProjectiveSpectrum 𝒜` satisfies `η = vanishingIdeal Z`. -/
theorem asHomogeneousIdeal_eq_vanishingIdeal_of_isGenericPoint {η : ProjectiveSpectrum 𝒜}
    {Z : Set (ProjectiveSpectrum 𝒜)} (hη : IsGenericPoint η Z) :
    η.asHomogeneousIdeal = vanishingIdeal Z := by
  rw [← hη.def, vanishingIdeal_closure, vanishingIdeal_singleton]

/-- Every irreducible closed subset `Z ⊆ ProjectiveSpectrum 𝒜` admits a unique generic point. -/
theorem existsUnique_isGenericPoint_of_isIrreducible_of_isClosed {Z : Set (ProjectiveSpectrum 𝒜)}
    (hZ_irr : IsIrreducible Z) (hZ_closed : IsClosed Z) :
    ∃! η : ProjectiveSpectrum 𝒜, IsGenericPoint η Z :=
  let ⟨η, hη⟩ := QuasiSober.sober hZ_irr hZ_closed; ⟨η, hη, fun _ hη' ↦ hη'.eq hη⟩

end ClosedsAndSobriety

end ProjectiveSpectrum

/-! ### 5. Standard degree grading on `R[X]` and separation witnesses over `ℚ` -/

namespace Polynomial

section HomogeneousSubmodule

/-- The `n`-th homogeneous monomial submodule `R · X^n ≤ R[X]`, `LinearMap.range (monomial n)`. -/
noncomputable def homogeneousSubmodule (R : Type*) [Semiring R] (n : ℕ) : Submodule R R[X] :=
  LinearMap.range (Polynomial.monomial n)

theorem homogeneousSubmodule_def (R : Type*) [Semiring R] (n : ℕ) :
    homogeneousSubmodule R n = LinearMap.range (Polynomial.monomial n) := rfl

@[simp, grind =] theorem mem_homogeneousSubmodule_iff {R : Type*} [Semiring R] {n : ℕ} {p : R[X]} :
    p ∈ homogeneousSubmodule R n ↔ ∃ r : R, Polynomial.monomial n r = p := Iff.rfl

/-- `Polynomial.X ^ n` has homogeneous degree `n` in `homogeneousSubmodule R`. -/
theorem X_pow_mem_homogeneousSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    (X : R[X]) ^ n ∈ homogeneousSubmodule R n := ⟨1, Polynomial.monomial_one_right_eq_X_pow n⟩

/-- `Polynomial.X` has homogeneous degree `1` in `homogeneousSubmodule R`. -/
theorem X_mem_homogeneousSubmodule (R : Type*) [Semiring R] :
    (X : R[X]) ∈ homogeneousSubmodule R 1 := ⟨1, Polynomial.monomial_one_one_eq_X⟩

/-- `Polynomial.homogeneousSubmodule R` endows `R[X]` with a `SetLike.GradedMonoid` structure. -/
instance instSetLikeGradedMonoidHomogeneousSubmodule (R : Type*) [Semiring R] :
    SetLike.GradedMonoid (homogeneousSubmodule R) where
  one_mem := ⟨1, Polynomial.monomial_zero_one⟩
  mul_mem := fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
    ⟨a * b, by rw [← ha, ← hb, Polynomial.monomial_mul_monomial]⟩

/-- Canonical `ℕ`-indexed `GradedAlgebra` instance on `R[X]` given by monomial degree. -/
noncomputable instance instGradedAlgebraHomogeneousSubmodule (R : Type*) [CommSemiring R] :
    GradedAlgebra (homogeneousSubmodule R) :=
  let g1 : homogeneousSubmodule R 1 := ⟨X, X_mem_homogeneousSubmodule R⟩
  GradedAlgebra.ofAlgHom (homogeneousSubmodule R)
    (Polynomial.aeval (DirectSum.of (fun n ↦ homogeneousSubmodule R n) 1 g1))
    (by ext1; simp [g1])
    (by
      rintro n ⟨_, ⟨r, rfl⟩⟩
      simp only [aeval_monomial]
      have hpow : (DirectSum.of (fun m ↦ homogeneousSubmodule R m) 1 g1) ^ n =
          DirectSum.of (fun m ↦ homogeneousSubmodule R m) n
            ⟨X ^ n, X_pow_mem_homogeneousSubmodule R n⟩ := by
        induction n with
        | zero =>
          rw [pow_zero]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl rfl)
        | succ m ih =>
          rw [pow_succ, ih, DirectSum.of_mul_of]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl (pow_succ X m).symm)
      rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← DirectSum.of_smul]
      congr 1; ext1
      rw [SetLike.val_smul, smul_eq_C_mul, C_mul_X_pow_eq_monomial])

@[simp, grind =] theorem coe_decompose_homogeneousSubmodule (R : Type*) [CommSemiring R]
    (p : R[X]) (n : ℕ) : (DirectSum.decompose (homogeneousSubmodule R) p n : R[X]) =
      Polynomial.monomial n (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [coeff_add, (Polynomial.monomial n).map_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, hf, hg]
  | monomial k r =>
    have hmem : Polynomial.monomial k r ∈ homogeneousSubmodule R k := ⟨r, rfl⟩
    by_cases hkn : k = n
    · subst hkn; rw [DirectSum.decompose_of_mem_same _ hmem, coeff_monomial_same]
    · rw [DirectSum.decompose_of_mem_ne _ hmem hkn, coeff_monomial_of_ne _ (Ne.symm hkn), map_zero]

/-- Under `homogeneousSubmodule R`, the irrelevant ideal of `R[X]` equals `Ideal.span {X}`. -/
theorem toIdeal_irrelevant_homogeneousSubmodule (R : Type*) [CommRing R] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule R)).toIdeal = Ideal.span {(X : R[X])} := by
  refine le_antisymm ?_ ?_
  · rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    rintro i hi p ⟨r, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_add_of_le' hi
    rw [← C_mul_X_pow_eq_monomial, pow_succ]
    exact Ideal.mem_span_singleton.mpr ⟨C r * X ^ k, by ring⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, HomogeneousIdeal.mem_iff]
    exact HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule R) Nat.one_pos
      (X_mem_homogeneousSubmodule R)

/-- Homogeneous ideal of `R[X]` generated by `X ^ 2` under `homogeneousSubmodule R`. -/
noncomputable def spanXSqHomogeneousIdeal (R : Type*) [CommRing R] :
    HomogeneousIdeal (homogeneousSubmodule R) :=
  ⟨Ideal.span {(X : R[X]) ^ 2},
    Ideal.isHomogeneous_span_singleton _ ⟨2, X_pow_mem_homogeneousSubmodule R 2⟩⟩

theorem spanXSqHomogeneousIdeal_def (R : Type*) [CommRing R] :
    spanXSqHomogeneousIdeal R =
      ⟨Ideal.span {(X : R[X]) ^ 2},
        Ideal.isHomogeneous_span_singleton (homogeneousSubmodule R)
          ⟨2, X_pow_mem_homogeneousSubmodule R 2⟩⟩ := rfl

@[simp, grind =] theorem toIdeal_spanXSqHomogeneousIdeal (R : Type*) [CommRing R] :
    (spanXSqHomogeneousIdeal R).toIdeal = Ideal.span {(X : R[X]) ^ 2} := rfl

end HomogeneousSubmodule

section RationalWitnesses

private lemma one_notMem_span_X_rat : (1 : ℚ[X]) ∉ Ideal.span {(X : ℚ[X])} := fun h1 ↦ by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
  have hev := congrArg (Polynomial.eval 0) hq
  simp at hev

private lemma X_notMem_span_X_sq_rat : (X : ℚ[X]) ∉ Ideal.span {(X : ℚ[X]) ^ 2} := fun hX ↦ by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hX
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hq
  simp [sq, mul_assoc] at hc

/-- Separation witness (a.1): on `ℚ[X]` with its standard degree grading, the zero homogeneous
ideal `⊥` is both radical and saturated. -/
theorem isRadical_and_isSaturated_bot_rat :
    (⊥ : HomogeneousIdeal (homogeneousSubmodule ℚ)).toIdeal.IsRadical ∧
      (⊥ : HomogeneousIdeal (homogeneousSubmodule ℚ)).IsSaturated := by
  refine ⟨Ideal.isPrime_bot.isRadical, ?_⟩
  rw [← HomogeneousIdeal.not_irrelevant_le_iff_isSaturated Ideal.isPrime_bot]
  exact fun hle ↦ Polynomial.X_ne_zero <| Ideal.mem_bot.mp <|
    hle (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ℚ) Nat.one_pos
      (X_mem_homogeneousSubmodule ℚ))

/-- Separation witness (a.2): on `ℚ[X]`, the irrelevant homogeneous ideal `(X)` is radical yet not
saturated. -/
theorem isRadical_and_not_isSaturated_irrelevant_rat :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ)).toIdeal.IsRadical ∧
      ¬ (HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ)).IsSaturated := by
  have hmax : (HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ)).toIdeal.IsMaximal := by
    refine TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant (k := ℚ) (homogeneousSubmodule ℚ) ?_
    rintro _ ⟨c, rfl⟩; exact Algebra.mem_bot.mpr ⟨c, rfl⟩
  refine ⟨hmax.isPrime.isRadical, fun hsat ↦ ?_⟩
  have h1 : (1 : ℚ[X]) ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ) :=
    hsat fun g hg ↦ by simpa using hg
  rw [← HomogeneousIdeal.mem_iff, toIdeal_irrelevant_homogeneousSubmodule] at h1
  exact one_notMem_span_X_rat h1

/-- In `ℚ[X]`, the irrelevant colon of `(X)` equals `⊤` and is strictly larger than `(X)`. -/
theorem irrelevantColon_irrelevant_eq_top_and_ne_rat :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ)).irrelevantColon = ⊤ ∧
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ)).irrelevantColon ≠
        HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ) := by
  refine ⟨HomogeneousIdeal.irrelevantColon_irrelevant, ?_⟩
  rw [HomogeneousIdeal.irrelevantColon_irrelevant]
  intro h
  have htop := congrArg HomogeneousIdeal.toIdeal h.symm
  rw [toIdeal_irrelevant_homogeneousSubmodule] at htop
  exact one_notMem_span_X_rat (htop.symm ▸ Submodule.mem_top)

/-- Separation witness (a.3): on `ℚ[X]`, the homogeneous ideal `(X ^ 2)` is neither radical nor
saturated. -/
theorem not_isRadical_and_not_isSaturated_spanXSq_rat :
    ¬ (spanXSqHomogeneousIdeal ℚ).toIdeal.IsRadical ∧
      ¬ (spanXSqHomogeneousIdeal ℚ).IsSaturated := by
  refine ⟨fun hrad ↦ X_notMem_span_X_sq_rat
    (hrad ⟨2, Ideal.subset_span (Set.mem_singleton ((X : ℚ[X]) ^ 2))⟩),
    fun hsat ↦ X_notMem_span_X_sq_rat ?_⟩
  change (X : ℚ[X]) ∈ (spanXSqHomogeneousIdeal ℚ).toIdeal
  rw [HomogeneousIdeal.mem_iff]
  refine hsat fun g hg ↦ ?_
  rw [← HomogeneousIdeal.mem_iff, toIdeal_irrelevant_homogeneousSubmodule] at hg
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
  rw [← HomogeneousIdeal.mem_iff, toIdeal_spanXSqHomogeneousIdeal]
  exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩

/-- Separation witness (a.4): on `ℚ[X]`, the three distinct homogeneous ideals `(X)` (radical,
non-saturated), `(X ^ 2)` (neither radical nor saturated), and `⊤` (both radical and saturated)
all have empty projective zero locus. -/
theorem zeroLocus_irrelevant_and_spanXSq_and_top_eq_empty_rat :
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ℚ)
        ((HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ)) : Set ℚ[X]) = ∅ ∧
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ℚ)
        ((spanXSqHomogeneousIdeal ℚ) : Set ℚ[X]) = ∅ ∧
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ℚ)
        ((⊤ : HomogeneousIdeal (homogeneousSubmodule ℚ)) : Set ℚ[X]) = ∅ := by
  refine ⟨(ProjectiveSpectrum.zeroLocus_eq_empty_iff _).mpr fun _ hg ↦ Ideal.le_radical hg, ?_,
    ProjectiveSpectrum.zeroLocus_univ _⟩
  rw [ProjectiveSpectrum.zeroLocus_eq_empty_iff]
  intro g hg
  rw [← HomogeneousIdeal.mem_iff, toIdeal_irrelevant_homogeneousSubmodule] at hg
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
  exact ⟨2, Ideal.mem_span_singleton.mpr ⟨q ^ 2, by ring⟩⟩

/-- Separation witness (b.1): `ProjectiveSpectrum (homogeneousSubmodule ℚ)` is nonempty. -/
theorem nonempty_projectiveSpectrum_homogeneousSubmodule_rat :
    Nonempty (ProjectiveSpectrum (homogeneousSubmodule ℚ)) :=
  ⟨⟨⊥, Ideal.isPrime_bot, (HomogeneousIdeal.not_irrelevant_le_iff_isSaturated
    Ideal.isPrime_bot).mpr isRadical_and_isSaturated_bot_rat.2⟩⟩

/-- The graded quotient ring `ℚ[X] ⧸ Ideal.span {X ^ 2}` is `Nontrivial`. -/
instance instNontrivialQuotientSpanXSqRat :
    Nontrivial (ℚ[X] ⧸ (spanXSqHomogeneousIdeal ℚ).toIdeal) := by
  rw [Ideal.Quotient.nontrivial_iff, toIdeal_spanXSqHomogeneousIdeal]
  intro htop
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (htop.symm ▸ (Submodule.mem_top : (1 : ℚ[X]) ∈ ⊤))
  have hev := congrArg (Polynomial.eval 0) hq
  simp at hev

/-- The degree-`1` piece of `ℚ[X] ⧸ Ideal.span {X ^ 2}` under `quotientGrading` is `Nontrivial`. -/
instance instNontrivialQuotientGradingSpanXSqOneRat :
    Nontrivial ((spanXSqHomogeneousIdeal ℚ).quotientGrading 1) := by
  refine ⟨⟨0, ⟨Ideal.Quotient.mk _ X,
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (X_mem_homogeneousSubmodule ℚ)⟩, fun h ↦ ?_⟩⟩
  have h0 : Ideal.Quotient.mk (spanXSqHomogeneousIdeal ℚ).toIdeal X = 0 :=
    (congrArg Subtype.val h).symm
  rw [Ideal.Quotient.eq_zero_iff_mem, toIdeal_spanXSqHomogeneousIdeal] at h0
  exact X_notMem_span_X_sq_rat h0

/-- Separation witness (b.2): despite `ℚ[X] ⧸ Ideal.span {X ^ 2}` being nontrivial with a
nontrivial degree-`1` piece, its projective spectrum under `quotientGrading` is empty. -/
theorem isEmpty_projectiveSpectrum_quotientGrading_spanXSq_rat :
    IsEmpty (ProjectiveSpectrum (spanXSqHomogeneousIdeal ℚ).quotientGrading) := by
  rw [ProjectiveSpectrum.isEmpty_iff_forall_isNilpotent]
  intro d hd y hy
  obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
  refine ⟨2, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, toIdeal_spanXSqHomogeneousIdeal]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_add_of_le' hd
  rw [← C_mul_X_pow_eq_monomial]
  refine Ideal.mem_span_singleton.mpr ⟨C (r ^ 2) * X ^ (2 * k), ?_⟩
  rw [map_pow]
  ring

end RationalWitnesses

end Polynomial
