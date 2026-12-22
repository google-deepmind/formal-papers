module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Two-Sided Prime Ideals and Two-Sided Prime Spectrum of a Unital Semiring

We define two-sided prime ideals `Ideal.IsTwoSidedPrime` of an arbitrary (not necessarily
commutative) unital semiring `S`, prove the elementwise McCoy characterization
`Ideal.isTwoSidedPrime_iff_forall_mul_mem` and equivalence with `Ideal.IsPrime` in the commutative
case, and construct the Zariski topological space `TwoSidedPrimeSpectrum S`. We establish singleton
closures `closure {P} = zeroLocus P`, the `T₀` separation axiom
`TwoSidedPrimeSpectrum.instT0Space`, and the Zariski homeomorphism
`TwoSidedPrimeSpectrum S ≃ₜ PrimeSpectrum S` when `S` is commutative.

## Main declarations

* `Ideal.IsTwoSidedPrime`: two-sided prime ideals of a unital semiring `S`.
* `Ideal.isTwoSidedPrime_iff_forall_mul_mem`: elementwise McCoy characterization of two-sided prime
  ideals.
* `Ideal.isTwoSidedPrime_iff_isPrime`: equivalence with `Ideal.IsPrime` for commutative semirings.
* `TwoSidedPrimeSpectrum`, `TwoSidedPrimeSpectrum.zeroLocus`,
  `TwoSidedPrimeSpectrum.instTopologicalSpace`: the two-sided prime spectrum with its Zariski
  topology.
* `TwoSidedPrimeSpectrum.closure_singleton`, `TwoSidedPrimeSpectrum.instT0Space`: singleton
  closures and `T₀` separation for `TwoSidedPrimeSpectrum S`.
* `TwoSidedPrimeSpectrum.homeomorphPrimeSpectrum`: Zariski homeomorphism with `PrimeSpectrum S`
  for commutative semirings `S`.

## References

* Peyman Nasehpour, *Covering conditions for ideals in semirings*, arXiv:2411.10725 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Two-Sided Prime Ideals of a Unital Semiring -/

namespace Ideal
section TwoSidedPrime
variable {S : Type*} [Semiring S]

/-- A left ideal `P` of a unital semiring `S` is two-sided prime if it is two-sided, proper
(`P ≠ ⊤`), and satisfies `J₁ ≤ P ∨ J₂ ≤ P` whenever `J₁, J₂` are two-sided ideals
with `∀ a ∈ J₁, ∀ b ∈ J₂, a * b ∈ P`. -/
class IsTwoSidedPrime (P : Ideal S) : Prop extends P.IsTwoSided where
  /-- A two-sided prime ideal is proper (`P ≠ ⊤`). -/
  ne_top : P ≠ ⊤
  /-- Two-sided ideal primality:
  `(∀ a ∈ J₁, ∀ b ∈ J₂, a * b ∈ P) → J₁ ≤ P ∨ J₂ ≤ P`. -/
  le_or_le_of_mul_subset :
    ∀ {J₁ J₂ : Ideal S} [J₁.IsTwoSided] [J₂.IsTwoSided],
      (∀ a ∈ J₁, ∀ b ∈ J₂, a * b ∈ P) → J₁ ≤ P ∨ J₂ ≤ P

/-- Characterization of two-sided prime ideals in terms of two-sidedness, properness, and
ideal-product primality. -/
@[grind =] theorem isTwoSidedPrime_iff {P : Ideal S} :
    P.IsTwoSidedPrime ↔ P.IsTwoSided ∧ P ≠ ⊤ ∧
      ∀ ⦃J₁ J₂ : Ideal S⦄ [J₁.IsTwoSided] [J₂.IsTwoSided],
        (∀ a ∈ J₁, ∀ b ∈ J₂, a * b ∈ P) → J₁ ≤ P ∨ J₂ ≤ P :=
  ⟨fun h ↦ ⟨h.toIsTwoSided, h.ne_top, fun _ _ _ _ hsub ↦ h.le_or_le_of_mul_subset hsub⟩,
    fun h ↦ @IsTwoSidedPrime.mk S _ P h.1 h.2.1 fun hsub ↦ h.2.2 hsub⟩

/-- Ideal-product form of two-sided primality: `J₁ * J₂ ≤ P → J₁ ≤ P ∨ J₂ ≤ P`. -/
theorem IsTwoSidedPrime.le_or_le_of_mul_le {P J₁ J₂ : Ideal S} [P.IsTwoSidedPrime]
    [J₁.IsTwoSided] [J₂.IsTwoSided] (h : J₁ * J₂ ≤ P) : J₁ ≤ P ∨ J₂ ≤ P :=
  IsTwoSidedPrime.le_or_le_of_mul_subset (Ideal.mul_le.mp h)

/-- Elementwise McCoy characterization of two-sided prime ideals: `P` is two-sided prime if and
only if `P.IsTwoSided`, `P ≠ ⊤`, and `(∀ x : S, a * x * b ∈ P) → a ∈ P ∨ b ∈ P`. -/
theorem isTwoSidedPrime_iff_forall_mul_mem {P : Ideal S} :
    P.IsTwoSidedPrime ↔
      P.IsTwoSided ∧ P ≠ ⊤ ∧
        ∀ a b : S, (∀ x : S, a * x * b ∈ P) → a ∈ P ∨ b ∈ P := by
  refine ⟨fun hP ↦ ⟨hP.toIsTwoSided, hP.ne_top, fun a b hab ↦ ?_⟩,
    fun ⟨h2, hne, hmccoy⟩ ↦
      @IsTwoSidedPrime.mk S _ P h2 hne fun {J₁ J₂} _ _ hsub ↦ ?_⟩
  · let J₁ : Ideal S := Ideal.span {a} * ⊤
    let J₂ : Ideal S := Ideal.span {b} * ⊤
    have haJ₁ : a ∈ J₁ :=
      mul_one a ▸ Submodule.mul_mem_mul (mem_span_singleton_self a) trivial
    have hbJ₂ : b ∈ J₂ :=
      mul_one b ▸ Submodule.mul_mem_mul (mem_span_singleton_self b) trivial
    have hmul : J₁ * J₂ ≤ P := Ideal.mul_le.mpr fun u hu v hv ↦
      Submodule.mul_induction_on hu
        (fun r hr x _ ↦ by
          obtain ⟨r', rfl⟩ := mem_span_singleton'.mp hr
          exact Submodule.mul_induction_on hv
            (fun s hs y _ ↦ by
              obtain ⟨s', rfl⟩ := mem_span_singleton'.mp hs
              have heq : r' * a * x * (s' * b * y) = r' * (a * (x * s') * b) * y := by
                simp only [mul_assoc]
              exact heq ▸ P.mul_mem_right y (P.mul_mem_left r' (hab (x * s'))))
            (fun _ _ hz hw ↦ mul_add (r' * a * x) _ _ ▸ P.add_mem hz hw))
        (fun _ _ hx hy ↦ add_mul _ _ v ▸ P.add_mem hx hy)
    exact (hP.le_or_le_of_mul_le hmul).imp (fun h ↦ h haJ₁) (fun h ↦ h hbJ₂)
  · by_contra! hnot; rcases hnot with ⟨hJ₁, hJ₂⟩
    obtain ⟨a, haJ₁, haP⟩ := Set.not_subset.mp hJ₁
    obtain ⟨b, hbJ₂, hbP⟩ := Set.not_subset.mp hJ₂
    exact (hmccoy a b fun x ↦ hsub (a * x) (J₁.mul_mem_right x haJ₁) b hbJ₂).elim haP hbP

end TwoSidedPrime

/-- Over a commutative semiring `S`, two-sided prime ideals coincide with ordinary prime ideals. -/
theorem isTwoSidedPrime_iff_isPrime {S : Type*} [CommSemiring S] {P : Ideal S} :
    P.IsTwoSidedPrime ↔ P.IsPrime := by
  rw [isTwoSidedPrime_iff_forall_mul_mem, isPrime_iff]
  refine ⟨fun ⟨_, hne, hmccoy⟩ ↦ ⟨hne, fun {a b} hab ↦ hmccoy a b fun x ↦ ?_⟩,
    fun ⟨hne, hmem⟩ ↦ ⟨inferInstance, hne, fun a b hab ↦ ?_⟩⟩
  · have heq : a * x * b = x * (a * b) := by rw [mul_comm a x, mul_assoc]
    exact heq ▸ P.mul_mem_left x hab
  · simpa only [mul_one, one_mul] using hmem (hab 1)

/-- Positive `[Nontrivial]` witness: `(⊥ : Ideal ℕ)` is two-sided prime. -/
instance instIsTwoSidedPrimeBotNat : (⊥ : Ideal ℕ).IsTwoSidedPrime :=
  isTwoSidedPrime_iff_isPrime.mpr inferInstance

/-- Negative `[Nontrivial]` witness: `Ideal.span {(4 : ℕ)}` is not two-sided prime. -/
theorem not_isTwoSidedPrime_span_singleton_four_nat :
    ¬ (Ideal.span {(4 : ℕ)}).IsTwoSidedPrime := by
  rw [isTwoSidedPrime_iff_isPrime]; intro hP
  have h22 : (2 : ℕ) * 2 ∈ Ideal.span {(4 : ℕ)} := mem_span_singleton_self 4
  have h2 := (hP.mem_or_mem h22).elim id id
  rw [mem_span_singleton] at h2; exact absurd h2 (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for `Ideal.IsTwoSidedPrime` on `ℕ`. -/
theorem exists_isTwoSidedPrime_and_not_isTwoSidedPrime_nat :
    (∃ P : Ideal ℕ, P.IsTwoSidedPrime) ∧ ∃ I : Ideal ℕ, ¬ I.IsTwoSidedPrime :=
  ⟨⟨⊥, inferInstance⟩, ⟨Ideal.span {4}, not_isTwoSidedPrime_span_singleton_four_nat⟩⟩

end Ideal

/-! ### Two-Sided Prime Spectrum and Zariski Topology -/

/-- The two-sided prime spectrum `Spec₂(S)` of a unital semiring `S`, consisting of all two-sided
prime ideals of `S`. -/
@[ext]
structure TwoSidedPrimeSpectrum (S : Type*) [Semiring S] where
  /-- The underlying two-sided prime ideal of `S`. -/
  asIdeal : Ideal S
  /-- Proof that `asIdeal` is two-sided prime. -/
  isTwoSidedPrime : asIdeal.IsTwoSidedPrime

attribute [instance] TwoSidedPrimeSpectrum.isTwoSidedPrime

namespace TwoSidedPrimeSpectrum
section Zariski
variable {S : Type*} [Semiring S]

/-- `SetLike` instance identifying a point of `TwoSidedPrimeSpectrum S` with its underlying set. -/
instance instSetLike : SetLike (TwoSidedPrimeSpectrum S) S where
  coe P := P.asIdeal
  coe_injective _ _ h := TwoSidedPrimeSpectrum.ext (SetLike.coe_injective h)

/-- Coercion of a point of `TwoSidedPrimeSpectrum S` to `Set S` is its underlying ideal. -/
theorem coe_def (P : TwoSidedPrimeSpectrum S) : (P : Set S) = P.asIdeal := rfl

/-- Membership in a point of `TwoSidedPrimeSpectrum S` is membership in its underlying ideal. -/
theorem mem_iff {P : TwoSidedPrimeSpectrum S} {x : S} : x ∈ P ↔ x ∈ P.asIdeal := Iff.rfl

/-- The Zariski zero locus `V_S(s) = {P ∈ Spec₂(S) | s ⊆ P}` of a subset `s ⊆ S`. -/
def zeroLocus (s : Set S) : Set (TwoSidedPrimeSpectrum S) := {P | s ⊆ P.asIdeal}

/-- Definitional unfolding of `TwoSidedPrimeSpectrum.zeroLocus`. -/
theorem zeroLocus_def (s : Set S) :
    zeroLocus s = {P : TwoSidedPrimeSpectrum S | s ⊆ P.asIdeal} := rfl

/-- A two-sided prime ideal belongs to `zeroLocus s` if and only if it contains `s`. -/
@[simp, grind =] theorem mem_zeroLocus_iff {s : Set S} {P : TwoSidedPrimeSpectrum S} :
    P ∈ zeroLocus s ↔ s ⊆ P.asIdeal := Iff.rfl

/-- The zero locus of the empty set is the entire two-sided prime spectrum. -/
@[simp] theorem zeroLocus_empty : zeroLocus (∅ : Set S) = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.empty_subset _⟩

/-- The zero locus of `{0}` is the entire two-sided prime spectrum. -/
@[simp] theorem zeroLocus_singleton_zero : zeroLocus ({0} : Set S) = Set.univ :=
  Set.ext fun P ↦
    ⟨fun _ ↦ trivial, fun _ ↦ Set.singleton_subset_iff.mpr P.asIdeal.zero_mem⟩

/-- The zero locus of `Set.univ` is empty, since every two-sided prime ideal is proper. -/
@[simp] theorem zeroLocus_univ : zeroLocus (Set.univ : Set S) = ∅ := by
  ext P; simp only [mem_zeroLocus_iff, Set.univ_subset_iff, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ P.isTwoSidedPrime.ne_top
    (P.asIdeal.eq_top_iff_one.mpr (Set.eq_univ_iff_forall.mp h 1))

/-- `zeroLocus` turns indexed unions into indexed intersections. -/
theorem zeroLocus_iUnion {ι : Sort*} (f : ι → Set S) :
    zeroLocus (⋃ i, f i) = ⋂ i, zeroLocus (f i) := by
  ext P; simp only [mem_zeroLocus_iff, Set.iUnion_subset_iff, Set.mem_iInter]

/-- `zeroLocus` turns set unions `⋃₀ C` into intersections. -/
theorem zeroLocus_sUnion (C : Set (Set S)) :
    zeroLocus (⋃₀ C) = ⋂ s ∈ C, zeroLocus s := by
  ext P; simp only [mem_zeroLocus_iff, Set.sUnion_subset_iff, Set.mem_iInter]

/-- Binary union identity for zero loci of two-sided ideals:
`V_S(J₁) ∪ V_S(J₂) = V_S(J₁ * J₂)`. -/
theorem zeroLocus_union_of_isTwoSided (J₁ J₂ : Ideal S) [J₁.IsTwoSided] [J₂.IsTwoSided] :
    zeroLocus (J₁ : Set S) ∪ zeroLocus (J₂ : Set S) =
      zeroLocus ((J₁ * J₂ : Ideal S) : Set S) := by
  ext P; simp only [Set.mem_union, mem_zeroLocus_iff, SetLike.coe_subset_coe]
  exact ⟨fun h ↦ h.elim Ideal.mul_le_left.trans Ideal.mul_le_right.trans,
    fun h ↦ P.isTwoSidedPrime.le_or_le_of_mul_le h⟩

private lemma isTwoSided_iSup {ι : Sort*} (J : ι → Ideal S) (hJ : ∀ i, (J i).IsTwoSided) :
    (⨆ i, J i).IsTwoSided := by
  have heq : (⨆ i, J i) * ⊤ = ⨆ i, J i :=
    (Ideal.iSup_mul J ⊤).trans (iSup_congr fun i ↦ @Ideal.mul_top _ _ (J i) (hJ i))
  exact heq ▸ inferInstance

/-- The Zariski topology on `TwoSidedPrimeSpectrum S`, whose closed sets are precisely the zero
loci `zeroLocus (J : Set S)` of two-sided ideals `J` of `S`. -/
instance instTopologicalSpace : TopologicalSpace (TwoSidedPrimeSpectrum S) :=
  TopologicalSpace.ofClosed
    {Z | ∃ (J : Ideal S) (_ : J.IsTwoSided), Z = zeroLocus (J : Set S)}
    ⟨⊤, inferInstance, by rw [Submodule.top_coe, zeroLocus_univ]⟩
    (fun A hA ↦ by
      let K : Ideal S :=
        ⨆ (J : {J : Ideal S // J.IsTwoSided}) (_ : zeroLocus (J.val : Set S) ∈ A), J.val
      refine ⟨K, isTwoSided_iSup _ fun J ↦ isTwoSided_iSup _ fun _ ↦ J.property, ?_⟩
      ext P; rw [Set.mem_sInter, mem_zeroLocus_iff, SetLike.coe_subset_coe, iSup_le_iff]
      refine ⟨fun h J ↦ iSup_le fun hJA ↦ SetLike.coe_subset_coe.mp (h _ hJA),
        fun h Z hZ ↦ ?_⟩
      obtain ⟨J, hJ2, rfl⟩ := hA hZ
      exact SetLike.coe_subset_coe.mpr (iSup_le_iff.mp (h ⟨J, hJ2⟩) hZ))
    (by
      rintro _ ⟨J₁, h₁, rfl⟩ _ ⟨J₂, h₂, rfl⟩
      exact ⟨J₁ * J₂, inferInstance, zeroLocus_union_of_isTwoSided J₁ J₂⟩)

/-- A subset of `TwoSidedPrimeSpectrum S` is Zariski open iff its complement is the zero locus of
a two-sided ideal of `S`. -/
theorem isOpen_iff {U : Set (TwoSidedPrimeSpectrum S)} :
    IsOpen U ↔ ∃ (J : Ideal S) (_ : J.IsTwoSided), Uᶜ = zeroLocus (J : Set S) := Iff.rfl

/-- A subset of `TwoSidedPrimeSpectrum S` is Zariski closed iff it is the zero locus of a
two-sided ideal of `S`. -/
theorem isClosed_iff {Z : Set (TwoSidedPrimeSpectrum S)} :
    IsClosed Z ↔ ∃ (J : Ideal S) (_ : J.IsTwoSided), Z = zeroLocus (J : Set S) := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_compl]

/-- Every two-sided ideal `J` of `S` defines a closed zero locus in `TwoSidedPrimeSpectrum S`. -/
theorem isClosed_zeroLocus_of_isTwoSided (J : Ideal S) [hJ : J.IsTwoSided] :
    IsClosed (zeroLocus (J : Set S)) := isClosed_iff.mpr ⟨J, hJ, rfl⟩

/-- The Zariski closure of a singleton `{P}` in `TwoSidedPrimeSpectrum S` is
`zeroLocus (P.asIdeal : Set S)`. -/
theorem closure_singleton (P : TwoSidedPrimeSpectrum S) :
    closure ({P} : Set (TwoSidedPrimeSpectrum S)) = zeroLocus (P.asIdeal : Set S) := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr Set.Subset.rfl)
      (isClosed_zeroLocus_of_isTwoSided P.asIdeal)) ?_
  obtain ⟨J, _, hcl⟩ := isClosed_iff.mp (isClosed_closure (s := ({P} : Set _)))
  have hJP : (J : Set S) ⊆ P.asIdeal := by
    have hP : P ∈ closure ({P} : Set (TwoSidedPrimeSpectrum S)) := subset_closure rfl
    rwa [hcl, mem_zeroLocus_iff] at hP
  intro Q hQ
  rw [hcl, mem_zeroLocus_iff]
  exact hJP.trans hQ

/-- The Zariski topology on `TwoSidedPrimeSpectrum S` satisfies the `T₀` separation axiom. -/
instance instT0Space : T0Space (TwoSidedPrimeSpectrum S) := by
  rw [t0Space_iff_inseparable]
  intro P Q hPQ
  have hcl : zeroLocus (P.asIdeal : Set S) = zeroLocus (Q.asIdeal : Set S) := by
    rw [← closure_singleton P, ← closure_singleton Q, inseparable_iff_closure_eq.mp hPQ]
  have hPQ_le : P.asIdeal ≤ Q.asIdeal :=
    SetLike.coe_subset_coe.mp (mem_zeroLocus_iff.mp (hcl ▸ mem_zeroLocus_iff.mpr Set.Subset.rfl))
  have hQP_le : Q.asIdeal ≤ P.asIdeal :=
    SetLike.coe_subset_coe.mp
      (mem_zeroLocus_iff.mp (hcl.symm ▸ mem_zeroLocus_iff.mpr Set.Subset.rfl))
  exact TwoSidedPrimeSpectrum.ext (le_antisymm hPQ_le hQP_le)

end Zariski

/-- Positive `[Nontrivial]` witness: `TwoSidedPrimeSpectrum ℕ` has at least two distinct points,
witnessed by `⊥` and `Ideal.span {(2 : ℕ)}`. -/
instance instNontrivialNat : Nontrivial (TwoSidedPrimeSpectrum ℕ) where
  exists_pair_ne := by
    have h2 : (Ideal.span {(2 : ℕ)}).IsTwoSidedPrime := by
      rw [Ideal.isTwoSidedPrime_iff_isPrime, Ideal.isPrime_iff]
      refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
      · have h1 : (1 : ℕ) ∈ Ideal.span {(2 : ℕ)} := htop ▸ Submodule.mem_top
        rw [Ideal.mem_span_singleton] at h1
        exact absurd h1 (by decide)
      · rw [Ideal.mem_span_singleton] at hab
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod] at hab
        simp only [Ideal.mem_span_singleton, Nat.dvd_iff_mod_eq_zero]
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
    refine ⟨⟨⊥, inferInstance⟩, ⟨Ideal.span {2}, h2⟩, fun h ↦ ?_⟩
    have heq : (⊥ : Ideal ℕ) = Ideal.span {2} := congrArg TwoSidedPrimeSpectrum.asIdeal h
    have hmem : (2 : ℕ) ∈ Ideal.span {(2 : ℕ)} := Ideal.mem_span_singleton_self 2
    rw [← heq, Ideal.mem_bot] at hmem
    exact absurd hmem (by decide)

section CommSemiring

/-- Over a commutative semiring `S`, the identity on underlying prime ideals is a Zariski
homeomorphism `TwoSidedPrimeSpectrum S ≃ₜ _root_.PrimeSpectrum S`. -/
def homeomorphPrimeSpectrum (S : Type*) [CommSemiring S] :
    TwoSidedPrimeSpectrum S ≃ₜ _root_.PrimeSpectrum S where
  toFun P := ⟨P.asIdeal, Ideal.isTwoSidedPrime_iff_isPrime.mp P.isTwoSidedPrime⟩
  invFun P := ⟨P.asIdeal, Ideal.isTwoSidedPrime_iff_isPrime.mpr P.isPrime⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
    obtain ⟨I, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    exact isClosed_zeroLocus_of_isTwoSided I
  continuous_invFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
    obtain ⟨J, _, rfl⟩ := isClosed_iff.mp hZ
    exact _root_.PrimeSpectrum.isClosed_zeroLocus (J : Set S)

/-- The underlying ideal of `homeomorphPrimeSpectrum S P` is `P.asIdeal`. -/
@[simp, grind =] theorem homeomorphPrimeSpectrum_asIdeal {S : Type*} [CommSemiring S]
    (P : TwoSidedPrimeSpectrum S) : (homeomorphPrimeSpectrum S P).asIdeal = P.asIdeal := rfl

/-- The underlying ideal of `(homeomorphPrimeSpectrum S).symm P` is `P.asIdeal`. -/
@[simp, grind =] theorem homeomorphPrimeSpectrum_symm_asIdeal {S : Type*} [CommSemiring S]
    (P : _root_.PrimeSpectrum S) : ((homeomorphPrimeSpectrum S).symm P).asIdeal = P.asIdeal := rfl

/-- The homeomorphism `homeomorphPrimeSpectrum S` identifies Zariski zero loci of arbitrary
subsets `s : Set S`. -/
theorem homeomorphPrimeSpectrum_preimage_zeroLocus {S : Type*} [CommSemiring S] (s : Set S) :
    homeomorphPrimeSpectrum S ⁻¹' _root_.PrimeSpectrum.zeroLocus s = zeroLocus s := rfl

end CommSemiring
end TwoSidedPrimeSpectrum
