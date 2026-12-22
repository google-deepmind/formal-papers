module

public import PaperLib.Order.Lattice.PrimeLattice.Basic

/-!
# The Finite-or-Cofinite Boolean Algebra

Develops the finite-or-cofinite Boolean subalgebra `PaperLib.Order.FiniteOrCofinite X`
consisting of all subsets `A : Set X` such that `A.Finite ∨ Aᶜ.Finite`, providing an explicit
example of a Boolean algebra that is prime-separated (`PaperLib.Order.HasEnoughInfPrimes`) and
sup-meet distributive (`PaperLib.Order.IsSupMeetDistrib`), yet not a complete lattice whenever
`X` is infinite.

## Main definitions

- `PaperLib.Order.FiniteOrCofinite`: bundled finite-or-cofinite subsets of `X`, equipped with
  `SetLike`, `BooleanAlgebra`, and `@[simp, norm_cast]` coercion lemmas.
- `PaperLib.Order.FiniteOrCofinite.singleton`: singleton subset `{x}` in
  `PaperLib.Order.FiniteOrCofinite X`.

## Main results

- `PaperLib.Order.FiniteOrCofinite.instHasEnoughInfPrimes`,
  `PaperLib.Order.FiniteOrCofinite.infPrime_compl_singleton`,
  `PaperLib.Order.FiniteOrCofinite.infPrime_iff`: classification of meet-primes in
  `PaperLib.Order.FiniteOrCofinite X` as complements of singletons and proof that
  `PaperLib.Order.FiniteOrCofinite X` has enough meet-primes.
- `PaperLib.Order.FiniteOrCofinite.isLUB_iff_sUnion_eq`,
  `PaperLib.Order.FiniteOrCofinite.instIsSupMeetDistrib`: characterization of existing least
  upper bounds in `PaperLib.Order.FiniteOrCofinite X` via ambient unions and proof of sup-meet
  distributivity.
- `PaperLib.Order.FiniteOrCofinite.exists_no_isLUB_of_infinite`: non-completeness witness for
  infinite `X`.
- `PaperLib.Order.nontrivial_finiteOrCofinite_nat`,
  `PaperLib.Order.hasEnoughInfPrimes_finiteOrCofinite_nat`,
  `PaperLib.Order.isSupMeetDistrib_finiteOrCofinite_nat`,
  `PaperLib.Order.exists_no_isLUB_finiteOrCofinite_nat`: concrete non-vacuity and
  non-completeness witnesses on `ℕ`.

## References

- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, `ISBN 978-3-0348-0018-1`, `MR2768581`.
- G. Birkhoff, *Lattice Theory*, American Mathematical Society, 1940.
* Renan Maneli Mezabarba, *Pointless proofs of the Menger and Rothberger games*,
  arXiv:2102.12901 (2021) (source licensed under CC BY 4.0).

## Tags

finite-or-cofinite, Boolean algebra, meet-prime, sup-meet distributivity, non-complete lattice
-/

public section

namespace PaperLib.Order

/-- The Boolean subalgebra of finite or cofinite subsets of a type `X`. -/
@[ext]
structure FiniteOrCofinite (X : Type*) where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Either the subset or its complement is finite. -/
  finite_or_compl_finite : carrier.Finite ∨ carrierᶜ.Finite

namespace FiniteOrCofinite

section BooleanAlgebra

variable {X : Type*}

/-- `SetLike` instance identifying `PaperLib.Order.FiniteOrCofinite X` with its carrier set. -/
instance instSetLike : SetLike (FiniteOrCofinite X) X where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `PaperLib.Order.FiniteOrCofinite X` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (FiniteOrCofinite X) :=
  .ofSetLike (FiniteOrCofinite X)

@[simp]
lemma carrier_eq_coe (A : FiniteOrCofinite X) : A.carrier = (A : Set X) := rfl

@[simp]
lemma coe_mk (s : Set X) (hs : s.Finite ∨ sᶜ.Finite) :
    ((⟨s, hs⟩ : FiniteOrCofinite X) : Set X) = s := rfl

@[simp]
lemma mem_mk {s : Set X} {hs : s.Finite ∨ sᶜ.Finite} {x : X} :
    x ∈ (⟨s, hs⟩ : FiniteOrCofinite X) ↔ x ∈ s := Iff.rfl

/-- Coercion version of `finite_or_compl_finite`: either `(A : Set X)` or `(A : Set X)ᶜ` is
finite. -/
theorem finite_or_compl_finite_coe (A : FiniteOrCofinite X) :
    (A : Set X).Finite ∨ (A : Set X)ᶜ.Finite :=
  A.finite_or_compl_finite

/-- Closure of finite-or-cofinite subsets under union. -/
theorem finite_or_compl_finite_union {A B : Set X} (hA : A.Finite ∨ Aᶜ.Finite)
    (hB : B.Finite ∨ Bᶜ.Finite) : (A ∪ B).Finite ∨ (A ∪ B)ᶜ.Finite := by
  rcases hA with hAf | hAc
  · rcases hB with hBf | hBc
    · exact Or.inl (hAf.union hBf)
    · exact Or.inr (hBc.subset (by rw [Set.compl_union]; exact Set.inter_subset_right))
  · exact Or.inr (hAc.subset (by rw [Set.compl_union]; exact Set.inter_subset_left))

/-- Closure of finite-or-cofinite subsets under complementation. -/
theorem finite_or_compl_finite_compl {A : Set X} (hA : A.Finite ∨ Aᶜ.Finite) :
    Aᶜ.Finite ∨ (Aᶜ)ᶜ.Finite := by
  rcases hA with hAf | hAc
  · exact Or.inr (by simpa only [compl_compl] using hAf)
  · exact Or.inl hAc

/-- Closure of finite-or-cofinite subsets under intersection. -/
theorem finite_or_compl_finite_inter {A B : Set X} (hA : A.Finite ∨ Aᶜ.Finite)
    (hB : B.Finite ∨ Bᶜ.Finite) : (A ∩ B).Finite ∨ (A ∩ B)ᶜ.Finite := by
  rcases hA with hAf | hAc
  · exact Or.inl (hAf.subset Set.inter_subset_left)
  · rcases hB with hBf | hBc
    · exact Or.inl (hBf.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_inter]; exact hAc.union hBc)

/-- Bottom element `∅` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instBot : Bot (FiniteOrCofinite X) where
  bot := ⟨∅, Or.inl Set.finite_empty⟩

/-- Top element `Set.univ` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instTop : Top (FiniteOrCofinite X) where
  top := ⟨Set.univ, Or.inr (by simpa only [Set.compl_univ] using Set.finite_empty)⟩

/-- Binary join `∪` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instMax : Max (FiniteOrCofinite X) where
  max A B := ⟨(A : Set X) ∪ B, finite_or_compl_finite_union A.finite_or_compl_finite_coe
    B.finite_or_compl_finite_coe⟩

/-- Binary meet `∩` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instMin : Min (FiniteOrCofinite X) where
  min A B := ⟨(A : Set X) ∩ B, finite_or_compl_finite_inter A.finite_or_compl_finite_coe
    B.finite_or_compl_finite_coe⟩

/-- Complement `ᶜ` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instCompl : Compl (FiniteOrCofinite X) where
  compl A := ⟨(A : Set X)ᶜ, finite_or_compl_finite_compl A.finite_or_compl_finite_coe⟩

/-- Set difference `\` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instSDiff : SDiff (FiniteOrCofinite X) where
  sdiff A B := ⟨(A : Set X) \ B, by
    rw [Set.sdiff_eq]
    exact finite_or_compl_finite_inter A.finite_or_compl_finite_coe
      (finite_or_compl_finite_compl B.finite_or_compl_finite_coe)⟩

/-- Heyting implication `⇨` in `PaperLib.Order.FiniteOrCofinite X`. -/
instance instHImp : HImp (FiniteOrCofinite X) where
  himp A B := ⟨(A : Set X) ⇨ B, by
    rw [himp_eq]
    exact finite_or_compl_finite_union B.finite_or_compl_finite_coe
      (finite_or_compl_finite_compl A.finite_or_compl_finite_coe)⟩

/-- Default inhabitant `⊥` of `PaperLib.Order.FiniteOrCofinite X`. -/
instance instInhabited : Inhabited (FiniteOrCofinite X) := ⟨⊥⟩

@[simp, norm_cast]
lemma coe_bot : ((⊥ : FiniteOrCofinite X) : Set X) = ∅ := rfl

@[simp, norm_cast]
lemma coe_top : ((⊤ : FiniteOrCofinite X) : Set X) = Set.univ := rfl

@[simp, norm_cast]
lemma coe_sup (A B : FiniteOrCofinite X) :
    ((A ⊔ B : FiniteOrCofinite X) : Set X) = (A : Set X) ∪ B := rfl

@[simp, norm_cast]
lemma coe_inf (A B : FiniteOrCofinite X) :
    ((A ⊓ B : FiniteOrCofinite X) : Set X) = (A : Set X) ∩ B := rfl

@[simp, norm_cast]
lemma coe_compl (A : FiniteOrCofinite X) :
    ((Aᶜ : FiniteOrCofinite X) : Set X) = (A : Set X)ᶜ := rfl

@[simp, norm_cast]
lemma coe_sdiff (A B : FiniteOrCofinite X) :
    ((A \ B : FiniteOrCofinite X) : Set X) = (A : Set X) \ B := rfl

@[simp, norm_cast]
lemma coe_himp (A B : FiniteOrCofinite X) :
    ((A ⇨ B : FiniteOrCofinite X) : Set X) = (A : Set X) ⇨ B := rfl

@[norm_cast]
lemma coe_le_coe {A B : FiniteOrCofinite X} : (A : Set X) ≤ B ↔ A ≤ B := Iff.rfl

@[norm_cast]
lemma mem_coe {x : X} {A : FiniteOrCofinite X} : x ∈ (A : Set X) ↔ x ∈ A := Iff.rfl

/-- `PaperLib.Order.FiniteOrCofinite X` is a Boolean algebra under set-theoretic operations. -/
instance instBooleanAlgebra : BooleanAlgebra (FiniteOrCofinite X) :=
  SetLike.coe_injective.booleanAlgebra _ .rfl .rfl coe_sup coe_inf coe_top coe_bot coe_compl
    coe_sdiff coe_himp

/-- Whenever `X` is nonempty, `PaperLib.Order.FiniteOrCofinite X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty X] : Nontrivial (FiniteOrCofinite X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hx : x ∈ (⊥ : FiniteOrCofinite X) := h ▸ (Set.mem_univ x : x ∈ (⊤ : FiniteOrCofinite X))
  exact Set.notMem_empty x hx

end BooleanAlgebra

section SingletonsAndPrimes

variable {X : Type*}

/-- The singleton `{x}` viewed as an element of `PaperLib.Order.FiniteOrCofinite X`. -/
@[expose]
def singleton (x : X) : FiniteOrCofinite X :=
  ⟨{x}, Or.inl (Set.finite_singleton x)⟩

/-- Unfolding equation for `PaperLib.Order.FiniteOrCofinite.singleton`. -/
lemma singleton_def (x : X) :
    singleton x = ⟨{x}, Or.inl (Set.finite_singleton x)⟩ := rfl

@[simp, norm_cast]
lemma coe_singleton (x : X) : ((singleton x : FiniteOrCofinite X) : Set X) = {x} := rfl

@[simp]
lemma mem_singleton {x y : X} : y ∈ singleton x ↔ y = x := Iff.rfl

/-- Every co-singleton `(singleton x)ᶜ` is meet-prime (`InfPrime`) in
`PaperLib.Order.FiniteOrCofinite X`. -/
theorem infPrime_compl_singleton (x : X) : InfPrime (singleton x)ᶜ := by
  refine ⟨not_isMax_iff_ne_top.mpr fun h ↦ ?_, fun U V hUV ↦ ?_⟩
  · have hx : x ∈ (singleton x)ᶜ := h.symm ▸ (Set.mem_univ x : x ∈ (⊤ : FiniteOrCofinite X))
    exact hx rfl
  · by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · have hxUV : x ∈ (U ⊓ V : FiniteOrCofinite X) := ⟨hxU, hxV⟩
        exact False.elim ((hUV hxUV) rfl)
      · exact Or.inr fun y hy hxy ↦ hxV (hxy ▸ hy)
    · exact Or.inl fun y hy hxy ↦ hxU (hxy ▸ hy)

/-- An element `Q` of `PaperLib.Order.FiniteOrCofinite X` is meet-prime (`InfPrime`) if and only
if `Q` is the complement of a singleton `(singleton x)ᶜ`. -/
theorem infPrime_iff {Q : FiniteOrCofinite X} : InfPrime Q ↔ ∃ x : X, Q = (singleton x)ᶜ := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · have hne : Q ≠ ⊤ := not_isMax_iff_ne_top.mp hQ.not_isMax
    obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top Q hne
    refine ⟨x, SetLike.coe_injective (Set.ext fun y ↦ ?_)⟩
    simp only [coe_compl, coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, SetLike.mem_coe]
    refine ⟨fun hyQ hyx ↦ hx (hyx ▸ hyQ), fun hyx ↦ ?_⟩
    by_contra hyQ
    have hinf : (Q ⊔ singleton x) ⊓ (Q ⊔ singleton y) ≤ Q := by
      rw [← sup_inf_left]
      refine sup_le le_rfl (fun z hz ↦ ?_)
      rcases hz with ⟨hzx, hzy⟩
      exact False.elim (hyx ((mem_singleton.mp hzy).symm.trans (mem_singleton.mp hzx)))
    rcases hQ.inf_le.mp hinf with hxle | hyle
    · exact hx (hxle (le_sup_right (a := Q) (mem_singleton.mpr rfl)))
    · exact hyQ (hyle (le_sup_right (a := Q) (mem_singleton.mpr rfl)))
  · rintro ⟨x, rfl⟩
    exact infPrime_compl_singleton x

/-- For every type `X`, `PaperLib.Order.FiniteOrCofinite X` has enough meet-primes, witnessed by
co-singletons `(singleton x)ᶜ`. -/
instance instHasEnoughInfPrimes : HasEnoughInfPrimes (FiniteOrCofinite X) where
  exists_infPrime_le_not_le {A B} hAB := by
    rw [← SetLike.coe_subset_coe, Set.not_subset] at hAB
    obtain ⟨x, hxA, hxB⟩ := hAB
    refine ⟨(singleton x)ᶜ, infPrime_compl_singleton x, fun y hy hxy ↦ hxB (hxy ▸ hy), ?_⟩
    intro hle
    exact (hle hxA) rfl

end SingletonsAndPrimes

section JoinsAndDistributivity

variable {X : Type*}

/-- A subset `𝒜` of `PaperLib.Order.FiniteOrCofinite X` has least upper bound `S` if and only
if `(S : Set X)` coincides with the ambient set-theoretic union `⋃₀ (SetLike.coe '' 𝒜)`. -/
theorem isLUB_iff_sUnion_eq {𝒜 : Set (FiniteOrCofinite X)} {S : FiniteOrCofinite X} :
    IsLUB 𝒜 S ↔ (S : Set X) = ⋃₀ (SetLike.coe '' 𝒜) := by
  refine ⟨fun hS ↦ Set.Subset.antisymm ?_ ?_, fun hS ↦ ⟨?_, fun T hT ↦ ?_⟩⟩
  · intro x hxS
    by_contra hxU
    let T : FiniteOrCofinite X := S \ singleton x
    have hT_ub : T ∈ upperBounds 𝒜 := by
      intro A hA y hyA
      refine ⟨hS.1 hA hyA, ?_⟩
      rintro rfl
      exact hxU ⟨(A : Set X), ⟨A, hA, rfl⟩, hyA⟩
    have hST : S ≤ T := hS.2 hT_ub
    exact (hST hxS).2 rfl
  · exact Set.sUnion_subset fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ (SetLike.coe_subset_coe.mpr (hS.1 hA))
  · intro A hA
    rw [← SetLike.coe_subset_coe, hS]
    exact Set.subset_sUnion_of_mem ⟨A, hA, rfl⟩
  · rw [← SetLike.coe_subset_coe, hS]
    exact Set.sUnion_subset fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ (SetLike.coe_subset_coe.mpr (hT hA))

/-- For every type `X`, `PaperLib.Order.FiniteOrCofinite X` is sup-meet distributive. -/
instance instIsSupMeetDistrib : IsSupMeetDistrib (FiniteOrCofinite X) where
  isLUB_inf_image 𝒜 S B hS := by
    rw [isLUB_iff_sUnion_eq] at hS ⊢
    ext x
    simp only [coe_inf, Set.mem_inter_iff, hS, Set.mem_sUnion, Set.mem_image,
      exists_exists_and_eq_and, SetLike.mem_coe]
    exact ⟨fun ⟨⟨A, hA, hxA⟩, hxB⟩ ↦ ⟨A, hA, hxA, hxB⟩,
      fun ⟨A, hA, hxA, hxB⟩ ↦ ⟨⟨A, hA, hxA⟩, hxB⟩⟩

/-- Whenever `X` is infinite, `PaperLib.Order.FiniteOrCofinite X` is not complete: the family of
even singletons along `Infinite.natEmbedding X` has no least upper bound in
`PaperLib.Order.FiniteOrCofinite X`. -/
theorem exists_no_isLUB_of_infinite [Infinite X] :
    ∃ 𝒜 : Set (FiniteOrCofinite X), ¬ ∃ S : FiniteOrCofinite X, IsLUB 𝒜 S := by
  let f : ℕ ↪ X := _root_.Infinite.natEmbedding X
  let E : Set X := Set.range fun n : ℕ ↦ f (2 * n)
  let 𝒜 : Set (FiniteOrCofinite X) := singleton '' E
  refine ⟨𝒜, ?_⟩
  rintro ⟨S, hS⟩
  rw [isLUB_iff_sUnion_eq] at hS
  have hUnion : ⋃₀ (SetLike.coe '' 𝒜) = E := by
    ext y
    simp only [𝒜, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, coe_singleton,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hxE, hyx⟩ ↦ hyx ▸ hxE, fun hyE ↦ ⟨y, hyE, rfl⟩⟩
  rw [hUnion] at hS
  have hE_inf : E.Infinite :=
    Set.infinite_range_of_injective (f.injective.comp fun a b h ↦ by omega)
  have hOdd_sub : (Set.range fun n : ℕ ↦ f (2 * n + 1)) ⊆ Eᶜ := by
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have hEq : 2 * m = 2 * n + 1 := f.injective hm
    omega
  have hOdd_inf : (Set.range fun n : ℕ ↦ f (2 * n + 1)).Infinite :=
    Set.infinite_range_of_injective (f.injective.comp fun a b h ↦ by omega)
  have hEc_inf : Eᶜ.Infinite := hOdd_inf.mono hOdd_sub
  rcases S.finite_or_compl_finite_coe with hfin | hcfin
  · exact hE_inf (hS ▸ hfin)
  · exact hEc_inf (hS ▸ hcfin)

end JoinsAndDistributivity

end FiniteOrCofinite

section NatWitnesses

/-- The finite-or-cofinite Boolean algebra `PaperLib.Order.FiniteOrCofinite ℕ` is nontrivial. -/
theorem nontrivial_finiteOrCofinite_nat : Nontrivial (FiniteOrCofinite ℕ) :=
  inferInstance

/-- The finite-or-cofinite Boolean algebra `PaperLib.Order.FiniteOrCofinite ℕ` has enough
meet-primes. -/
theorem hasEnoughInfPrimes_finiteOrCofinite_nat :
    HasEnoughInfPrimes (FiniteOrCofinite ℕ) :=
  inferInstance

/-- The finite-or-cofinite Boolean algebra `PaperLib.Order.FiniteOrCofinite ℕ` is sup-meet
distributive. -/
theorem isSupMeetDistrib_finiteOrCofinite_nat :
    IsSupMeetDistrib (FiniteOrCofinite ℕ) :=
  inferInstance

/-- The finite-or-cofinite Boolean algebra `PaperLib.Order.FiniteOrCofinite ℕ` is not complete:
some family of finite subsets lacks a least upper bound. -/
theorem exists_no_isLUB_finiteOrCofinite_nat :
    ∃ 𝒜 : Set (FiniteOrCofinite ℕ), ¬ ∃ S : FiniteOrCofinite ℕ, IsLUB 𝒜 S :=
  FiniteOrCofinite.exists_no_isLUB_of_infinite

end NatWitnesses

end PaperLib.Order
