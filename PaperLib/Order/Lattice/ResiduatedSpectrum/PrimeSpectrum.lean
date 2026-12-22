module

public import PaperLib.Order.Lattice.ResiduatedSpectrum.Basic
public import Mathlib.Order.Irreducible
public import Mathlib.Order.KrullDimension

import Mathlib.Order.Zorn

/-!
# Prime Filters, Krull Separation, Factor Congruences, and Krull Dimension

This module develops the prime filter spectrum, Krull prime-filter separation and intersection
theorems, Boolean factor congruences, direct indecomposability, subdirect irreducibility, and Krull
dimension for bounded commutative integral residuated lattices.

## Main declarations

- `ResiduatedLattice.RLFilter.IsProper`, `ResiduatedLattice.RLFilter.IsPrime`,
  `ResiduatedLattice.RLPrimeSpec`: proper filters (`F ≠ ⊤` / `⊥ ∉ F`), prime filters, and the
  inclusion-ordered prime spectrum `Spec(L)`.
- `ResiduatedLattice.RLFilter.instDistribLattice`, `ResiduatedLattice.RLCon.instDistribLattice`,
  `ResiduatedLattice.RLFilter.sup_principal_inf_sup_principal`,
  `ResiduatedLattice.RLFilter.isPrime_iff_infIrred`,
  `ResiduatedLattice.RLFilter.isPrime_iff_infPrime`: distributivity of `RLFilter L` and `RLCon L`,
  the principal-join meet identity `(F ⊔ principal x) ⊓ (F ⊔ principal y) = F ⊔ principal (x ⊔ y)`,
  and equivalence of `IsPrime`, `InfIrred`, and `InfPrime`.
- `ResiduatedLattice.RLFilter.exists_isPrime_disjoint_of_supClosed`,
  `ResiduatedLattice.RLFilter.exists_isPrime_notMem`,
  `ResiduatedLattice.RLFilter.eq_sInf_isPrime_ge`, `ResiduatedLattice.RLFilter.sInf_isPrime_eq_bot`:
  Krull prime-filter separation and intersection theorems.
- `ResiduatedLattice.RLCon.relComp`, `ResiduatedLattice.RLCon.IsFactorPair`,
  `ResiduatedLattice.IsComplementedIdempotent`, `ResiduatedLattice.IsDirectlyIndecomposable`,
  `ResiduatedLattice.IsSubdirectlyIrreducible`,
  `ResiduatedLattice.RLCon.isFactorPair_iff_exists_complemented`,
  `ResiduatedLattice.RLCon.productIsoOfCompl`,
  `ResiduatedLattice.isDirectlyIndecomposable_iff`,
  `ResiduatedLattice.IsSubdirectlyIrreducible.isDirectlyIndecomposable`: Boolean factor congruences,
  direct product decomposition `L ≃ (L / θ₁) × (L / θ₂)`, direct indecomposability, and subdirect
  irreducibility.
- `ResiduatedLattice.rlKrullDim`, `ResiduatedLattice.rlKrullDim_le_of_quotient`,
  `ResiduatedLattice.rlKrullDim_bool`, `ResiduatedLattice.rlKrullDim_godel_fin`,
  `ResiduatedLattice.rlKrullDim_godel_withTop_nat`: Krull dimension of `Spec(L)`, quotient
  monotonicity, and exact evaluations on `Bool`, `Godel (Fin (n + 2))`, and `Godel (WithTop ℕ)`.

## References

* Jiang Yang, Pengfei He, Juntao Wang, *On profiniteness and Hausdorffness of topological
  residuated lattices*, arXiv:2302.11333 (2023) (source licensed under CC BY 4.0).
-/

public section

section PrimeFiltersAndKrullSeparation

namespace ResiduatedLattice

namespace RLFilter

section Distributive
variable {L : Type*} [CommResiduatedLattice L]

@[simp, grind =] lemma mem_inf_iff {F G : RLFilter L} {x : L} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G :=
  Iff.rfl

@[simp, grind =] lemma mem_top_iff {x : L} : x ∈ (⊤ : RLFilter L) ↔ True := Iff.rfl

/-- Distributivity of the filter lattice `RLFilter L`. -/
instance instDistribLattice : DistribLattice (RLFilter L) where
  le_sup_inf F G H z hz := by
    obtain ⟨hz₁, hz₂⟩ := mem_inf_iff.mp hz
    obtain ⟨f₁, hf₁, g, hg, h₁⟩ := mem_sup_iff.mp hz₁
    obtain ⟨f₂, hf₂, h, hh, h₂⟩ := mem_sup_iff.mp hz₂
    refine mem_sup_iff.mpr ⟨f₁ ⊓ f₂, F.inf_mem hf₁ hf₂, g ⊔ h,
      mem_inf_iff.mpr ⟨G.mem_of_le hg le_sup_left, H.mem_of_le hh le_sup_right⟩, ?_⟩
    rw [ResiduatedLattice.mul_sup]
    exact sup_le ((CommResiduatedLattice.mul_le_mul inf_le_left le_rfl).trans h₁)
      ((CommResiduatedLattice.mul_le_mul inf_le_right le_rfl).trans h₂)

/-- Union of a nonempty chain of filters in `RLFilter L` is a filter. -/
@[expose]
def chainUnion {𝒞 : Set (RLFilter L)} (hchain : IsChain (· ≤ ·) 𝒞) (hne : 𝒞.Nonempty) :
    RLFilter L where
  val := ⋃ F ∈ 𝒞, (F : Set L)
  property := by
    obtain ⟨F₀, hF₀⟩ := hne
    refine ⟨Set.mem_iUnion₂.mpr ⟨F₀, hF₀, F₀.one_mem⟩,
      fun _ _ hx hxy ↦ ?_, fun _ _ hx hy ↦ ?_, fun _ _ hx hy ↦ ?_⟩
    · obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨F, hF, F.mem_of_le hxF hxy⟩
    · obtain ⟨F₁, hF₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨F₂, hF₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      rcases hchain.total hF₁ hF₂ with h₁₂ | h₂₁
      · exact Set.mem_iUnion₂.mpr ⟨F₂, hF₂, F₂.inf_mem (h₁₂ hx₁) hy₂⟩
      · exact Set.mem_iUnion₂.mpr ⟨F₁, hF₁, F₁.inf_mem hx₁ (h₂₁ hy₂)⟩
    · obtain ⟨F₁, hF₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨F₂, hF₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      rcases hchain.total hF₁ hF₂ with h₁₂ | h₂₁
      · exact Set.mem_iUnion₂.mpr ⟨F₂, hF₂, F₂.mul_mem (h₁₂ hx₁) hy₂⟩
      · exact Set.mem_iUnion₂.mpr ⟨F₁, hF₁, F₁.mul_mem hx₁ (h₂₁ hy₂)⟩

@[simp, grind =] lemma mem_chainUnion_iff {𝒞 : Set (RLFilter L)} (hchain : IsChain (· ≤ ·) 𝒞)
    (hne : 𝒞.Nonempty) {x : L} : x ∈ chainUnion hchain hne ↔ ∃ F ∈ 𝒞, x ∈ F := by
  change x ∈ ⋃ F ∈ 𝒞, (F : Set L) ↔ _
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

/-- A filter `F : RLFilter L` is proper if `F ≠ ⊤`. -/
@[expose]
def IsProper (F : RLFilter L) : Prop := F ≠ ⊤

lemma isProper_iff {F : RLFilter L} : F.IsProper ↔ F ≠ ⊤ := Iff.rfl

/-- `⊤ : RLFilter L` is never proper. -/
theorem not_isProper_top : ¬ (⊤ : RLFilter L).IsProper := fun h ↦ h rfl

/-- A filter `P : RLFilter L` is prime if it is proper and `x ⊔ y ∈ P → x ∈ P ∨ y ∈ P`. -/
@[expose]
def IsPrime (P : RLFilter L) : Prop :=
  P.IsProper ∧ ∀ ⦃x y : L⦄, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P

lemma isPrime_iff {P : RLFilter L} :
    P.IsPrime ↔ P.IsProper ∧ ∀ ⦃x y : L⦄, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl

lemma IsPrime.isProper {P : RLFilter L} (hP : P.IsPrime) : P.IsProper := hP.1

lemma IsPrime.ne_top {P : RLFilter L} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

lemma IsPrime.mem_or_mem {P : RLFilter L} (hP : P.IsPrime) {x y : L} (h : x ⊔ y ∈ P) :
    x ∈ P ∨ y ∈ P := hP.2 h

end Distributive

section BoundedOrderOnly
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]

/-- `F = ⊤` if and only if `⊥ ∈ F`. -/
theorem eq_top_iff_bot_mem {F : RLFilter L} : F = ⊤ ↔ (⊥ : L) ∈ F :=
  ⟨fun h ↦ h ▸ trivial, fun hbot ↦ ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ F.mem_of_le hbot bot_le⟩⟩

/-- `F` is proper if and only if `⊥ ∉ F`. -/
theorem isProper_iff_bot_notMem {F : RLFilter L} : F.IsProper ↔ (⊥ : L) ∉ F := by
  rw [isProper_iff, ne_eq, eq_top_iff_bot_mem]

lemma IsPrime.bot_notMem {P : RLFilter L} (hP : P.IsPrime) : (⊥ : L) ∉ P :=
  isProper_iff_bot_notMem.mp hP.1

end BoundedOrderOnly

section IntegralOnly
variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]

/-- Principal-join meet identity `(F ⊔ principal x) ⊓ (F ⊔ principal y) = F ⊔ principal (x ⊔ y)`. -/
theorem sup_principal_inf_sup_principal (F : RLFilter L) (x y : L) :
    (F ⊔ principal x) ⊓ (F ⊔ principal y) = F ⊔ principal (x ⊔ y) := by
  refine le_antisymm (fun z hz ↦ ?_) (le_inf
    (sup_le_sup_left (principal_le_iff.mpr
      ((principal x).mem_of_le (self_mem_principal x) le_sup_left)) F)
    (sup_le_sup_left (principal_le_iff.mpr
      ((principal y).mem_of_le (self_mem_principal y) le_sup_right)) F))
  obtain ⟨a, ha, _, ⟨m, hm⟩, h₁⟩ := mem_sup_iff.mp (mem_inf_iff.mp hz).1
  obtain ⟨b, hb, _, ⟨n, hn⟩, h₂⟩ := mem_sup_iff.mp (mem_inf_iff.mp hz).2
  refine mem_sup_iff.mpr ⟨a ⊓ b, F.inf_mem ha hb, (x ⊔ y) ^ (m * n), ⟨m * n, le_rfl⟩, ?_⟩
  calc (a ⊓ b) * (x ⊔ y) ^ (m * n)
      ≤ (a ⊓ b) * (x ^ m ⊔ y ^ n) :=
        CommResiduatedLattice.mul_le_mul le_rfl (CommResiduatedLattice.pow_mul_le_sup_pow x y m n)
    _ = (a ⊓ b) * x ^ m ⊔ (a ⊓ b) * y ^ n := ResiduatedLattice.mul_sup _ _ _
    _ ≤ z := sup_le ((CommResiduatedLattice.mul_le_mul inf_le_left hm).trans h₁)
        ((CommResiduatedLattice.mul_le_mul inf_le_right hn).trans h₂)

/-- A filter `P` is prime if and only if `P` is meet-prime (`InfPrime P`) in `RLFilter L`. -/
theorem isPrime_iff_infPrime {P : RLFilter L} : P.IsPrime ↔ InfPrime P := by
  rw [isPrime_iff, isProper_iff, InfPrime, not_isMax_iff_ne_top]
  refine and_congr_right fun _ ↦ ⟨fun hP F G hFG ↦ ?_, fun hmp x y hxy ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨x, hxF, hxP⟩ := Set.not_subset.mp hnot.1
    obtain ⟨y, hyG, hyP⟩ := Set.not_subset.mp hnot.2
    have hsup : x ⊔ y ∈ P :=
      hFG (mem_inf_iff.mpr ⟨F.mem_of_le hxF le_sup_left, G.mem_of_le hyG le_sup_right⟩)
    exact (hP hsup).elim hxP hyP
  · have hle : (P ⊔ principal x) ⊓ (P ⊔ principal y) ≤ P := by
      rw [sup_principal_inf_sup_principal]
      exact sup_le le_rfl (principal_le_iff.mpr hxy)
    exact (hmp hle).imp (fun h ↦ h ((le_sup_right : principal x ≤ P ⊔ principal x)
      (self_mem_principal x)))
      (fun h ↦ h ((le_sup_right : principal y ≤ P ⊔ principal y) (self_mem_principal y)))

/-- A filter `P` is prime if and only if `P` is meet-irreducible (`InfIrred P`) in `RLFilter L`. -/
theorem isPrime_iff_infIrred {P : RLFilter L} : P.IsPrime ↔ InfIrred P :=
  isPrime_iff_infPrime.trans (infPrime_iff_infIrred (a := P))

/-- Krull prime-filter separation: if `F : RLFilter L` is disjoint from a nonempty `⊔`-closed set
`I ⊆ L`, then there exists a prime filter `P ≥ F` disjoint from `I`. -/
theorem exists_isPrime_disjoint_of_supClosed {F : RLFilter L} {I : Set L} (hne : I.Nonempty)
    (hsup : ∀ ⦃u v : L⦄, u ∈ I → v ∈ I → u ⊔ v ∈ I) (hdisj : Disjoint (F : Set L) I) :
    ∃ P : RLFilter L, P.IsPrime ∧ F ≤ P ∧ Disjoint (P : Set L) I := by
  let ℱ : Set (RLFilter L) := {G | F ≤ G ∧ Disjoint (G : Set L) I}
  have hchain_ub : ∀ c ⊆ ℱ, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ ℱ, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain G₀ hG₀
    refine ⟨chainUnion hchain ⟨G₀, hG₀⟩, ⟨(hc hG₀).1.trans fun a ha ↦
      (mem_chainUnion_iff hchain ⟨G₀, hG₀⟩).mpr ⟨G₀, hG₀, ha⟩, Set.disjoint_left.mpr fun a ha haI ↦
        let ⟨G, hG, haG⟩ := (mem_chainUnion_iff hchain ⟨G₀, hG₀⟩).mp ha
        Set.disjoint_left.mp (hc hG).2 haG haI⟩,
      fun G hG a ha ↦ (mem_chainUnion_iff hchain ⟨G₀, hG₀⟩).mpr ⟨G, hG, ha⟩⟩
  obtain ⟨P, -, hmax⟩ := zorn_le_nonempty₀ ℱ hchain_ub F ⟨le_rfl, hdisj⟩
  obtain ⟨i₀, hi₀⟩ := hne
  have hprop : P.IsProper := isProper_iff.mpr fun htop ↦
    Set.disjoint_left.mp hmax.prop.2 (htop ▸ trivial : i₀ ∈ P) hi₀
  refine ⟨P, ⟨hprop, fun x y hxy ↦ ?_⟩, hmax.prop.1, hmax.prop.2⟩
  by_contra! hnot
  have hex : ∀ z : L, z ∉ P → ∃ u ∈ P ⊔ principal z, u ∈ I := fun z hz ↦ by
    by_contra! hno
    have hmem : P ⊔ principal z ∈ ℱ := ⟨hmax.prop.1.trans le_sup_left,
      Set.disjoint_left.mpr fun u hu huI ↦ hno u hu huI⟩
    exact hz (hmax.le_of_ge hmem le_sup_left
      ((le_sup_right : principal z ≤ P ⊔ principal z) (self_mem_principal z)))
  obtain ⟨u, huP, huI⟩ := hex x hnot.1
  obtain ⟨v, hvP, hvI⟩ := hex y hnot.2
  have huv : u ⊔ v ∈ (P ⊔ principal x) ⊓ (P ⊔ principal y) :=
    mem_inf_iff.mpr ⟨(P ⊔ principal x).mem_of_le huP le_sup_left,
      (P ⊔ principal y).mem_of_le hvP le_sup_right⟩
  rw [sup_principal_inf_sup_principal] at huv
  have huvP : u ⊔ v ∈ P := sup_le le_rfl (principal_le_iff.mpr hxy) huv
  exact Set.disjoint_left.mp hmax.prop.2 huvP (hsup huI hvI)

/-- Point separation by prime filters: if `a ∉ F`, there exists a prime filter `P ≥ F` with
`a ∉ P`. -/
theorem exists_isPrime_notMem {F : RLFilter L} {a : L} (ha : a ∉ F) :
    ∃ P : RLFilter L, P.IsPrime ∧ F ≤ P ∧ a ∉ P := by
  obtain ⟨P, hP, hFP, hdisj⟩ := exists_isPrime_disjoint_of_supClosed (F := F) (I := Set.Iic a)
    ⟨a, le_rfl⟩ (fun _ _ hu hv ↦ sup_le hu hv)
    (Set.disjoint_left.mpr fun x hxF hxa ↦ ha (F.mem_of_le hxF hxa))
  exact ⟨P, hP, hFP, fun haP ↦ Set.disjoint_left.mp hdisj haP le_rfl⟩

/-- Krull intersection theorem: every filter `F` equals the infimum of all prime filters containing
`F` (in particular for proper filters, where the family is nonempty). -/
theorem eq_sInf_isPrime_ge (F : RLFilter L) :
    F = sInf {P : RLFilter L | P.IsPrime ∧ F ≤ P} := by
  refine le_antisymm (le_sInf fun _ hP ↦ hP.2) fun a ha ↦ ?_
  by_contra haF
  obtain ⟨P, hP, hFP, haP⟩ := exists_isPrime_notMem haF
  exact haP (mem_sInf_iff.mp ha P ⟨hP, hFP⟩)

/-- On any integral commutative residuated lattice, the intersection of all prime filters
is `⊥ = {1}`. -/
theorem sInf_isPrime_eq_bot : sInf {P : RLFilter L | P.IsPrime} = (⊥ : RLFilter L) := by
  simpa using (eq_sInf_isPrime_ge (⊥ : RLFilter L)).symm

end IntegralOnly

section PrimeAndSeparation
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]

/-- On a nontrivial algebra, `⊥ : RLFilter L` is proper. -/
theorem isProper_bot [Nontrivial L] : (⊥ : RLFilter L).IsProper := by
  rw [isProper_iff_bot_notMem, mem_bot_iff_eq_one, IsIntegralResiduated.one_eq_top]
  exact bot_ne_top

/-- Pulling back a prime filter along an `RLHom` yields a prime filter. -/
theorem IsPrime.comap {M : Type*} [CommResiduatedLattice M] [BoundedOrder M]
    [IsIntegralResiduated M] (f : RLHom L M) {Q : RLFilter M} (hQ : Q.IsPrime) :
    (comap f Q).IsPrime :=
  ⟨isProper_iff_bot_notMem.mpr fun h ↦ hQ.bot_notMem (by simpa using h),
   fun x y hxy ↦ hQ.mem_or_mem (by simpa [f.map_sup] using hxy)⟩

/-- Every proper filter is contained in at least one prime filter. -/
theorem IsProper.exists_isPrime_ge {F : RLFilter L} (hF : F.IsProper) :
    ∃ P : RLFilter L, P.IsPrime ∧ F ≤ P := by
  obtain ⟨P, hP, hFP, -⟩ := exists_isPrime_notMem (isProper_iff_bot_notMem.mp hF)
  exact ⟨P, hP, hFP⟩

end PrimeAndSeparation

end RLFilter

/-- The prime filter spectrum `Spec(L) = {P : RLFilter L // P.IsPrime}`, ordered by inclusion. -/
@[ext] structure RLPrimeSpec (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] where
  /-- The underlying prime filter of `L`. -/
  toRLFilter : RLFilter L
  /-- Primality witness for `toRLFilter`. -/
  isPrime' : toRLFilter.IsPrime

namespace RLPrimeSpec
variable {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
  [CommResiduatedLattice M] [BoundedOrder M] [IsIntegralResiduated M]

/-- `SetLike` instance on `RLPrimeSpec L`. -/
instance instSetLike : SetLike (RLPrimeSpec L) L where
  coe P := P.toRLFilter
  coe_injective P Q h := by
    rcases P with ⟨P, hP⟩; rcases Q with ⟨Q, hQ⟩
    congr 1; exact RLFilter.ext (Set.ext_iff.mp h)

/-- Partial order on `RLPrimeSpec L` by set inclusion. -/
instance instPartialOrder : PartialOrder (RLPrimeSpec L) := PartialOrder.ofSetLike (RLPrimeSpec L)

@[simp, grind =] lemma mem_mk {P : RLFilter L} {hP : P.IsPrime} {x : L} :
    x ∈ (⟨P, hP⟩ : RLPrimeSpec L) ↔ x ∈ P := Iff.rfl

@[simp, grind =] lemma le_iff {P Q : RLPrimeSpec L} : P ≤ Q ↔ P.toRLFilter ≤ Q.toRLFilter := Iff.rfl

/-- `RLPrimeSpec L` is nonempty whenever `L` is nontrivial. -/
instance instNonempty [Nontrivial L] : Nonempty (RLPrimeSpec L) :=
  let ⟨P, hP, _⟩ := RLFilter.isProper_bot (L := L).exists_isPrime_ge; ⟨⟨P, hP⟩⟩

/-- Contravariant map `Spec(M) →o Spec(L)` induced by an `RLHom`. -/
@[expose]
def comap (f : RLHom L M) : RLPrimeSpec M →o RLPrimeSpec L where
  toFun Q := ⟨RLFilter.comap f Q.toRLFilter, Q.isPrime'.comap f⟩
  monotone' _ _ h _ hx := h hx

@[simp, grind =] lemma mem_comap (f : RLHom L M) (Q : RLPrimeSpec M) {x : L} :
    x ∈ comap f Q ↔ f x ∈ Q := Iff.rfl

/-- If `f : RLHom L M` is surjective, `RLPrimeSpec.comap f` is an order embedding. -/
@[expose]
def comapOrderEmbeddingOfSurjective (f : RLHom L M) (hf : Function.Surjective f) :
    RLPrimeSpec M ↪o RLPrimeSpec L :=
  OrderEmbedding.ofMapLEIff (comap f) fun {Q₁ Q₂} ↦
    ⟨fun h y hy ↦ let ⟨x, hx⟩ := hf y; hx ▸ @h x (by simp [hx, hy]), fun h _ hx ↦ h hx⟩

end RLPrimeSpec

end ResiduatedLattice

end PrimeFiltersAndKrullSeparation

section FactorCongruencesAndIndecomposability

namespace ResiduatedLattice

namespace RLCon
variable {L : Type*} [CommResiduatedLattice L]

@[simp, grind =] lemma mem_bot_iff {x y : L} : (x, y) ∈ (⊥ : RLCon L) ↔ x = y := by
  let eqCon : RLCon L := ⟨{p : L × L | p.1 = p.2},
    ⟨⟨⊥, Set.ext fun ⟨_, _⟩ ↦ by simp [LatticeCon.bot_apply]⟩,
      fun _ _ _ _ h₁ h₂ ↦ congrArg₂ (· * ·) h₁ h₂, fun _ _ _ _ h₁ h₂ ↦ congrArg₂ ldiv h₁ h₂,
      fun _ _ _ _ h₁ h₂ ↦ congrArg₂ rdiv h₁ h₂⟩⟩
  refine ⟨fun h ↦ h eqCon trivial, fun h θ _ ↦ ?_⟩
  rw [h]
  exact θ.isLatticeCongruence.refl y

@[simp, grind =] lemma mem_top_iff {x y : L} : (x, y) ∈ (⊤ : RLCon L) ↔ True := Iff.rfl

@[simp, grind =] lemma mem_inf_iff {θ₁ θ₂ : RLCon L} {p : L × L} :
    p ∈ θ₁ ⊓ θ₂ ↔ p ∈ θ₁ ∧ p ∈ θ₂ :=
  ⟨fun h ↦ ⟨(inf_le_left : θ₁ ⊓ θ₂ ≤ θ₁) h, (inf_le_right : θ₁ ⊓ θ₂ ≤ θ₂) h⟩,
   fun ⟨h₁, h₂⟩ _ hθ ↦ hθ.elim (fun h ↦ h ▸ h₁) (fun h ↦ h ▸ h₂)⟩

/-- Distributivity of `RLCon L` transported from `RLFilter L` via `rlFilterOrderIsoRLCon`. -/
instance instDistribLattice : DistribLattice (RLCon L) where
  le_sup_inf θ₁ θ₂ θ₃ := by
    let e : RLFilter L ≃o RLCon L := RLFilter.rlFilterOrderIsoRLCon (L := L)
    rw [← e.symm.le_iff_le]
    simpa [map_inf, map_sup] using
      (le_sup_inf :
        (e.symm θ₁ ⊔ e.symm θ₂) ⊓ (e.symm θ₁ ⊔ e.symm θ₃) ≤ e.symm θ₁ ⊔ (e.symm θ₂ ⊓ e.symm θ₃))

/-- Relational composition `θ₁ ∘ θ₂ = {(x, z) | ∃ y, (x, y) ∈ θ₁ ∧ (y, z) ∈ θ₂}` of congruences. -/
@[expose]
def relComp (θ₁ θ₂ : RLCon L) : Set (L × L) :=
  {p : L × L | ∃ y : L, (p.1, y) ∈ θ₁ ∧ (y, p.2) ∈ θ₂}

@[simp, grind =] lemma mem_relComp_iff {θ₁ θ₂ : RLCon L} {x z : L} :
    (x, z) ∈ relComp θ₁ θ₂ ↔ ∃ y : L, (x, y) ∈ θ₁ ∧ (y, z) ∈ θ₂ := Iff.rfl

/-- A pair `(θ₁, θ₂)` is a factor congruence pair if `θ₁ ⊓ θ₂ = ⊥` and `relComp θ₁ θ₂ = univ`. -/
@[expose]
def IsFactorPair (θ₁ θ₂ : RLCon L) : Prop :=
  θ₁ ⊓ θ₂ = ⊥ ∧ relComp θ₁ θ₂ = Set.univ

lemma isFactorPair_iff {θ₁ θ₂ : RLCon L} :
    IsFactorPair θ₁ θ₂ ↔ θ₁ ⊓ θ₂ = ⊥ ∧ relComp θ₁ θ₂ = Set.univ := Iff.rfl

end RLCon

section BoundedFactorDefs
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]

/-- Two elements `e, f : L` form a Boolean factor pair if `e ⊔ f = 1` and `e * f = ⊥`. -/
@[expose]
def IsBooleanComplementPair (e f : L) : Prop := e ⊔ f = 1 ∧ e * f = ⊥

lemma isBooleanComplementPair_iff {e f : L} :
    IsBooleanComplementPair e f ↔ e ⊔ f = 1 ∧ e * f = ⊥ := Iff.rfl

/-- An element `e : L` is a complemented idempotent if `∃ f : L, e ⊔ f = 1 ∧ e * f = ⊥`. -/
@[expose]
def IsComplementedIdempotent (e : L) : Prop := ∃ f : L, IsBooleanComplementPair e f

lemma isComplementedIdempotent_iff {e : L} :
    IsComplementedIdempotent e ↔ ∃ f : L, IsBooleanComplementPair e f := Iff.rfl

lemma IsBooleanComplementPair.symm {e f : L} (h : IsBooleanComplementPair e f) :
    IsBooleanComplementPair f e := ⟨by rw [sup_comm, h.1], by rw [mul_comm, h.2]⟩

lemma IsBooleanComplementPair.mul_self_left {e f : L} (h : IsBooleanComplementPair e f) :
    e * e = e := by
  calc e * e = (e * e) ⊔ ⊥ := (sup_bot_eq _).symm
    _ = (e * e) ⊔ (e * f) := by rw [h.2]
    _ = e * (e ⊔ f) := (ResiduatedLattice.mul_sup e e f).symm
    _ = e := by rw [h.1, mul_one]

lemma IsBooleanComplementPair.pow_eq_self {e f : L} (h : IsBooleanComplementPair e f) :
    ∀ {n : ℕ}, n ≠ 0 → e ^ n = e
  | 0, hn => (hn rfl).elim
  | 1, _ => pow_one e
  | n + 2, _ => by rw [pow_succ, h.pow_eq_self (Nat.succ_ne_zero n), h.mul_self_left]

lemma IsBooleanComplementPair.inf_eq_bot {e f : L} (h : IsBooleanComplementPair e f) :
    e ⊓ f = ⊥ := by
  refine le_bot_iff.mp ?_
  calc e ⊓ f = (e ⊓ f) * 1 := (mul_one _).symm
    _ = (e ⊓ f) * (e ⊔ f) := by rw [h.1]
    _ = (e ⊓ f) * e ⊔ (e ⊓ f) * f := ResiduatedLattice.mul_sup _ _ _
    _ ≤ f * e ⊔ e * f := sup_le_sup (CommResiduatedLattice.mul_le_mul inf_le_right le_rfl)
        (CommResiduatedLattice.mul_le_mul inf_le_left le_rfl)
    _ = ⊥ := by rw [mul_comm f e, h.2, bot_sup_eq]

end BoundedFactorDefs

section BoundedIntegralFactor
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]

lemma IsBooleanComplementPair.mem_principal_iff {e f x : L} (h : IsBooleanComplementPair e f) :
    x ∈ RLFilter.principal e ↔ e ≤ x :=
  ⟨fun ⟨n, hn⟩ ↦ by
      rcases eq_or_ne n 0 with rfl | hne
      · exact (IsIntegralResiduated.le_one e).trans (by simpa using hn)
      · exact (h.pow_eq_self hne) ▸ hn,
    fun hex ↦ ⟨1, by simpa using hex⟩⟩

lemma IsBooleanComplementPair.mem_toCon_iff_mul_eq {e f x y : L}
    (h : IsBooleanComplementPair e f) :
    (x, y) ∈ (RLFilter.principal e).toCon ↔ e * x = e * y := by
  rw [RLFilter.mem_toCon_iff, h.mem_principal_iff, h.mem_principal_iff,
    ← CommResiduatedLattice.mul_le_iff_le_himp, ← CommResiduatedLattice.mul_le_iff_le_himp]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm ?_ ?_, fun heq ↦ ⟨?_, ?_⟩⟩
  · calc e * x = e * e * x := by rw [h.mul_self_left]
      _ = e * (x * e) := by ac_rfl
      _ ≤ e * y := CommResiduatedLattice.mul_le_mul le_rfl h₁
  · calc e * y = e * e * y := by rw [h.mul_self_left]
      _ = e * (y * e) := by ac_rfl
      _ ≤ e * x := CommResiduatedLattice.mul_le_mul le_rfl h₂
  · rw [mul_comm]; exact heq.le.trans (CommResiduatedLattice.mul_le_right e y)
  · rw [mul_comm]; exact heq.symm.le.trans (CommResiduatedLattice.mul_le_right e x)

/-- Every Boolean complement pair `(e, f)` induces a factor congruence pair
`((principal e).toCon, (principal f).toCon)`. -/
theorem IsBooleanComplementPair.isFactorPair {e f : L} (h : IsBooleanComplementPair e f) :
    RLCon.IsFactorPair (RLFilter.principal e).toCon (RLFilter.principal f).toCon := by
  refine ⟨?_, Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_⟩
  · apply RLFilter.rlFilterOrderIsoRLCon.symm.injective
    rw [map_inf, map_bot]
    have h1 : RLFilter.rlFilterOrderIsoRLCon.symm (RLFilter.principal e).toCon =
        RLFilter.principal e := RLFilter.rlFilterOrderIsoRLCon.left_inv _
    have h2 : RLFilter.rlFilterOrderIsoRLCon.symm (RLFilter.principal f).toCon =
        RLFilter.principal f := RLFilter.rlFilterOrderIsoRLCon.left_inv _
    rw [h1, h2]
    ext z
    rw [RLFilter.mem_inf_iff, h.mem_principal_iff, h.symm.mem_principal_iff,
      RLFilter.mem_bot_iff_eq_one, ← sup_le_iff, h.1, IsIntegralResiduated.one_le_iff]
  · refine ⟨(e * x) ⊔ (f * y), ?_, ?_⟩
    · rw [h.mem_toCon_iff_mul_eq, ResiduatedLattice.mul_sup, ← mul_assoc, h.mul_self_left,
        ← mul_assoc, h.2, CommResiduatedLattice.bot_mul, sup_bot_eq]
    · rw [h.symm.mem_toCon_iff_mul_eq, ResiduatedLattice.mul_sup, ← mul_assoc, mul_comm f e, h.2,
        CommResiduatedLattice.bot_mul, ← mul_assoc, h.symm.mul_self_left, bot_sup_eq]

/-- Canonical direct-product decomposition `L ≃ (QuotientRL (principal e).toCon) ×
(QuotientRL (principal f).toCon)` induced by a Boolean complement pair `(e, f)`. -/
@[expose]
noncomputable def RLCon.productIsoOfCompl {e f : L} (h : IsBooleanComplementPair e f) :
    RLIso L (QuotientRL (RLFilter.principal e).toCon × QuotientRL (RLFilter.principal f).toCon) :=
  let θ₁ := (RLFilter.principal e).toCon
  let θ₂ := (RLFilter.principal f).toCon
  have hinj : Function.Injective (fun x : L ↦ (QuotientRL.mk θ₁ x, QuotientRL.mk θ₂ x)) := by
    intro x y hxy
    have h₁ : (x, y) ∈ θ₁ := (QuotientRL.mk_eq_mk_iff θ₁).mp (Prod.ext_iff.mp hxy).1
    have h₂ : (x, y) ∈ θ₂ := (QuotientRL.mk_eq_mk_iff θ₂).mp (Prod.ext_iff.mp hxy).2
    have hbot : (x, y) ∈ (⊥ : RLCon L) := h.isFactorPair.1 ▸ RLCon.mem_inf_iff.mpr ⟨h₁, h₂⟩
    exact RLCon.mem_bot_iff.mp hbot
  have hsurj : Function.Surjective (fun x : L ↦ (QuotientRL.mk θ₁ x, QuotientRL.mk θ₂ x)) := by
    rintro ⟨q₁, q₂⟩
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
      obtain ⟨z, hxz, hzy⟩ := Set.eq_univ_iff_forall.mp h.isFactorPair.2 (x, y)
      exact ⟨z, Prod.ext ((QuotientRL.mk_eq_mk_iff θ₁).mpr (θ₁.isLatticeCongruence.symm hxz))
        ((QuotientRL.mk_eq_mk_iff θ₂).mpr hzy)⟩
  { toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
    map_sup' := fun x y ↦ Prod.ext (QuotientRL.mk_sup θ₁ x y) (QuotientRL.mk_sup θ₂ x y)
    map_inf' := fun x y ↦ Prod.ext (QuotientRL.mk_inf θ₁ x y) (QuotientRL.mk_inf θ₂ x y)
    map_mul' := fun x y ↦ Prod.ext (QuotientRL.mk_mul θ₁ x y) (QuotientRL.mk_mul θ₂ x y)
    map_himp' := fun x y ↦ Prod.ext (QuotientRL.mk_himp θ₁ x y) (QuotientRL.mk_himp θ₂ x y)
    map_bot' := Prod.ext (QuotientRL.mk_bot θ₁) (QuotientRL.mk_bot θ₂)
    map_top' := Prod.ext (QuotientRL.mk_top θ₁) (QuotientRL.mk_top θ₂) }

@[simp, grind =] lemma RLCon.productIsoOfCompl_apply {e f : L} (h : IsBooleanComplementPair e f)
    (x : L) :
    RLCon.productIsoOfCompl h x =
      (QuotientRL.mk (RLFilter.principal e).toCon x,
       QuotientRL.mk (RLFilter.principal f).toCon x) := rfl

/-- Characterization of factor congruence pairs via Boolean complement pairs `(e, f)`. -/
theorem RLCon.isFactorPair_iff_exists_complemented {θ₁ θ₂ : RLCon L} :
    RLCon.IsFactorPair θ₁ θ₂ ↔
      ∃ e f : L, IsBooleanComplementPair e f ∧
        θ₁ = (RLFilter.principal e).toCon ∧ θ₂ = (RLFilter.principal f).toCon := by
  refine ⟨fun ⟨hinf, hcomp⟩ ↦ ?_, fun ⟨e, f, h, h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ h.isFactorPair⟩
  obtain ⟨e, he₁, he₂⟩ := RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hcomp (1, ⊥))
  obtain ⟨f, hf₂, hf₁⟩ :=
    RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hcomp (⊥, 1))
  have hf₁' : (f, ⊥) ∈ θ₁ := θ₁.isLatticeCongruence.symm hf₂
  have hf₂' : (1, f) ∈ θ₂ := θ₂.isLatticeCongruence.symm hf₁
  have hsup_pair : (e ⊔ f, 1) ∈ θ₁ ⊓ θ₂ := RLCon.mem_inf_iff.mpr
    ⟨by simpa [IsIntegralResiduated.one_eq_top] using
        θ₁.isLatticeCongruence.sup_compat (θ₁.isLatticeCongruence.symm he₁) hf₁',
     by simpa [IsIntegralResiduated.one_eq_top] using
        θ₂.isLatticeCongruence.sup_compat he₂ (θ₂.isLatticeCongruence.symm hf₂')⟩
  have hmul_pair : (e * f, ⊥) ∈ θ₁ ⊓ θ₂ := RLCon.mem_inf_iff.mpr
    ⟨by simpa using θ₁.isRLCongruence.2.1 (θ₁.isLatticeCongruence.symm he₁) hf₁',
     by simpa using θ₂.isRLCongruence.2.1 he₂ (θ₂.isLatticeCongruence.symm hf₂')⟩
  have hpair : IsBooleanComplementPair e f :=
    ⟨RLCon.mem_bot_iff.mp (hinf ▸ hsup_pair), RLCon.mem_bot_iff.mp (hinf ▸ hmul_pair)⟩
  have hθ₁ : θ₁ = (RLFilter.principal e).toCon := by
    apply RLFilter.rlFilterOrderIsoRLCon.symm.injective
    ext x
    rw [RLFilter.rlFilterOrderIsoRLCon_symm_apply, RLFilter.rlFilterOrderIsoRLCon_symm_apply,
      RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.toRLFilter_toNormalRLFilter]
    change x ∈ upOneOfRLCon θ₁ ↔ x ∈ RLFilter.principal e
    rw [hpair.mem_principal_iff]
    change leModCon (θ₁ : Set (L × L)) 1 x ↔ e ≤ x
    constructor
    · intro hx
      have hx1 : (x, 1) ∈ θ₁ := θ₁.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mpr
        ⟨θ₁.isLatticeCongruence.leModCon_of_le (IsIntegralResiduated.le_one x), hx⟩
      have hex₁ : (e ⊓ x, e) ∈ θ₁ := by
        simpa using θ₁.isLatticeCongruence.inf_compat (θ₁.isLatticeCongruence.refl e) hx1
      have hex₂ : (e ⊓ x, e) ∈ θ₂ := by
        have h1 : (⊥ ⊓ x, ⊥) ∈ θ₂ := by simpa using θ₂.isLatticeCongruence.refl (⊥ : L)
        exact θ₂.isLatticeCongruence.trans
          (θ₂.isLatticeCongruence.inf_compat he₂ (θ₂.isLatticeCongruence.refl x))
          (θ₂.isLatticeCongruence.trans h1 (θ₂.isLatticeCongruence.symm he₂))
      exact inf_eq_left.mp
        (RLCon.mem_bot_iff.mp (hinf ▸ RLCon.mem_inf_iff.mpr ⟨hex₁, hex₂⟩))
    · intro hex
      exact θ₁.isLatticeCongruence.leModCon_trans
        (θ₁.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mp he₁).1
        (θ₁.isLatticeCongruence.leModCon_of_le hex)
  have hθ₂ : θ₂ = (RLFilter.principal f).toCon := by
    have hsymm : RLCon.IsFactorPair θ₂ θ₁ :=
      ⟨by rw [inf_comm, hinf], Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ by
        obtain ⟨z, hyz, hzx⟩ := RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hcomp (y, x))
        exact RLCon.mem_relComp_iff.mpr
          ⟨z, θ₂.isLatticeCongruence.symm hzx, θ₁.isLatticeCongruence.symm hyz⟩⟩
    apply RLFilter.rlFilterOrderIsoRLCon.symm.injective
    ext x
    rw [RLFilter.rlFilterOrderIsoRLCon_symm_apply, RLFilter.rlFilterOrderIsoRLCon_symm_apply,
      RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.toRLFilter_toNormalRLFilter]
    change x ∈ upOneOfRLCon θ₂ ↔ x ∈ RLFilter.principal f
    rw [hpair.symm.mem_principal_iff]
    change leModCon (θ₂ : Set (L × L)) 1 x ↔ f ≤ x
    constructor
    · intro hx
      have hx1 : (x, 1) ∈ θ₂ := θ₂.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mpr
        ⟨θ₂.isLatticeCongruence.leModCon_of_le (IsIntegralResiduated.le_one x), hx⟩
      have hfx₂ : (f ⊓ x, f) ∈ θ₂ := by
        simpa using θ₂.isLatticeCongruence.inf_compat (θ₂.isLatticeCongruence.refl f) hx1
      have hfx₁ : (f ⊓ x, f) ∈ θ₁ := by
        have h1 : (⊥ ⊓ x, ⊥) ∈ θ₁ := by simpa using θ₁.isLatticeCongruence.refl (⊥ : L)
        exact θ₁.isLatticeCongruence.trans
          (θ₁.isLatticeCongruence.inf_compat hf₁' (θ₁.isLatticeCongruence.refl x))
          (θ₁.isLatticeCongruence.trans h1 (θ₁.isLatticeCongruence.symm hf₁'))
      exact inf_eq_left.mp
        (RLCon.mem_bot_iff.mp (hsymm.1 ▸ RLCon.mem_inf_iff.mpr ⟨hfx₂, hfx₁⟩))
    · intro hfx
      exact θ₂.isLatticeCongruence.leModCon_trans
        (θ₂.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mp hf₂').1
        (θ₂.isLatticeCongruence.leModCon_of_le hfx)
  exact ⟨e, f, hpair, hθ₁, hθ₂⟩

end BoundedIntegralFactor

section IndecomposabilityDefs
variable (L : Type*) [CommResiduatedLattice L]

/-- A commutative residuated lattice `L` is directly indecomposable if it is nontrivial and every
factor congruence pair is `(⊥, ⊤)` or `(⊤, ⊥)`. -/
@[expose]
def IsDirectlyIndecomposable : Prop :=
  Nontrivial L ∧ ∀ θ₁ θ₂ : RLCon L, RLCon.IsFactorPair θ₁ θ₂ →
    (θ₁ = ⊥ ∧ θ₂ = ⊤) ∨ (θ₁ = ⊤ ∧ θ₂ = ⊥)

lemma isDirectlyIndecomposable_iff_def :
    IsDirectlyIndecomposable L ↔
      Nontrivial L ∧ ∀ θ₁ θ₂ : RLCon L, RLCon.IsFactorPair θ₁ θ₂ →
        (θ₁ = ⊥ ∧ θ₂ = ⊤) ∨ (θ₁ = ⊤ ∧ θ₂ = ⊥) := Iff.rfl

/-- A commutative residuated lattice `L` is subdirectly irreducible if `Nontrivial (RLCon L)` and
`sInf {θ : RLCon L | θ ≠ ⊥} ≠ ⊥`. -/
@[expose]
def IsSubdirectlyIrreducible : Prop :=
  Nontrivial (RLCon L) ∧ sInf {θ : RLCon L | θ ≠ ⊥} ≠ ⊥

lemma isSubdirectlyIrreducible_iff :
    IsSubdirectlyIrreducible L ↔ Nontrivial (RLCon L) ∧ sInf {θ : RLCon L | θ ≠ ⊥} ≠ ⊥ := Iff.rfl

end IndecomposabilityDefs

section IndecomposabilityTheorems
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]

/-- `L` is directly indecomposable iff `L` is nontrivial and its only complemented idempotents are
`⊥` and `⊤`. -/
theorem isDirectlyIndecomposable_iff :
    IsDirectlyIndecomposable L ↔
      Nontrivial L ∧ ∀ e : L, IsComplementedIdempotent e → e = ⊥ ∨ e = ⊤ := by
  refine and_congr_right fun _ ↦ ⟨fun h e ⟨f, hef⟩ ↦ ?_, fun h θ₁ θ₂ hfac ↦ ?_⟩
  · rcases h _ _ hef.isFactorPair with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · right
      have he1 : e ∈ (⊥ : RLFilter L) := by
        have hm := RLFilter.self_mem_principal e
        rw [← RLFilter.rlFilterOrderIsoRLCon.symm_apply_apply (RLFilter.principal e),
          RLFilter.rlFilterOrderIsoRLCon_apply, h₁, map_bot] at hm
        exact hm
      rw [RLFilter.mem_bot_iff_eq_one.mp he1, IsIntegralResiduated.one_eq_top]
    · left
      have hbot : (⊥ : L) ∈ RLFilter.principal e := by
        have hm : (⊥ : L) ∈ (⊤ : RLFilter L) := trivial
        rw [← map_top RLFilter.rlFilterOrderIsoRLCon.symm, ← h₁,
          ← RLFilter.rlFilterOrderIsoRLCon_apply,
          RLFilter.rlFilterOrderIsoRLCon.symm_apply_apply] at hm
        exact hm
      exact le_bot_iff.mp (hef.mem_principal_iff.mp hbot)
  · obtain ⟨e, f, hef, rfl, rfl⟩ := RLCon.isFactorPair_iff_exists_complemented.mp hfac
    rcases h e ⟨f, hef⟩ with rfl | rfl
    · right
      have hf1 : f = 1 := by simpa using hef.1
      subst hf1
      have hpbot : RLFilter.principal (⊥ : L) = ⊤ :=
        RLFilter.eq_top_iff_bot_mem.mpr (RLFilter.self_mem_principal ⊥)
      have hpone : RLFilter.principal (1 : L) = ⊥ :=
        le_bot_iff.mp (RLFilter.principal_le_iff.mpr (⊥ : RLFilter L).one_mem)
      exact ⟨by rw [← RLFilter.rlFilterOrderIsoRLCon_apply, hpbot, map_top],
        by rw [← RLFilter.rlFilterOrderIsoRLCon_apply, hpone, map_bot]⟩
    · left
      have hf0 : f = ⊥ := by
        have htop : (⊤ : L) = 1 := IsIntegralResiduated.top_eq_one
        simpa [htop] using hef.2
      subst hf0
      have hp1 : RLFilter.principal (⊤ : L) = ⊥ := by
        rw [IsIntegralResiduated.top_eq_one]
        exact le_bot_iff.mp (RLFilter.principal_le_iff.mpr (⊥ : RLFilter L).one_mem)
      have hp0 : RLFilter.principal (⊥ : L) = ⊤ :=
        RLFilter.eq_top_iff_bot_mem.mpr (RLFilter.self_mem_principal ⊥)
      exact ⟨by rw [← RLFilter.rlFilterOrderIsoRLCon_apply, hp1, map_bot],
        by rw [← RLFilter.rlFilterOrderIsoRLCon_apply, hp0, map_top]⟩

/-- Filter characterization of `IsSubdirectlyIrreducible`: `Nontrivial L` and
`sInf {F : RLFilter L | F ≠ ⊥} ≠ ⊥`. -/
theorem isSubdirectlyIrreducible_iff_filters :
    IsSubdirectlyIrreducible L ↔ Nontrivial L ∧ sInf {F : RLFilter L | F ≠ ⊥} ≠ ⊥ := by
  let e : RLFilter L ≃o RLCon L := RLFilter.rlFilterOrderIsoRLCon
  have heq : e (sInf {F : RLFilter L | F ≠ ⊥}) = sInf {θ : RLCon L | θ ≠ ⊥} := by
    refine le_antisymm (le_sInf fun θ hθ ↦ ?_) ?_
    · rw [← e.apply_symm_apply θ, e.le_iff_le]
      apply sInf_le
      intro hbot
      apply hθ
      rw [← e.apply_symm_apply θ, hbot, map_bot]
    · rw [← e.symm.le_iff_le, e.symm_apply_apply]
      refine le_sInf fun F hF ↦ ?_
      rw [← e.le_iff_le, e.apply_symm_apply]
      apply sInf_le
      intro hbot
      exact hF (e.injective (hbot.trans (map_bot e).symm))
  refine ⟨fun ⟨hnt, hinf⟩ ↦ ?_, fun ⟨hnt, hinf⟩ ↦ ?_⟩
  · have hntL : Nontrivial L := by
      by_contra! hsub
      obtain ⟨θ₁, θ₂, hne⟩ := hnt
      exact hne (RLCon.ext fun ⟨x, y⟩ ↦ by
        rw [hsub.elim x y]
        exact ⟨fun _ ↦ θ₂.isLatticeCongruence.refl y, fun _ ↦ θ₁.isLatticeCongruence.refl y⟩)
    refine ⟨hntL, fun hbot ↦ hinf ?_⟩
    rw [← heq, hbot, map_bot]
  · have hbt : (⊥ : RLFilter L) ≠ ⊤ := RLFilter.isProper_bot
    refine ⟨⟨e ⊥, e ⊤, fun h ↦ hbt (e.injective h)⟩, fun hbot ↦ hinf ?_⟩
    exact e.injective (heq.trans hbot |>.trans (map_bot e).symm)

/-- Every subdirectly irreducible bounded commutative integral residuated lattice is directly
indecomposable. -/
theorem IsSubdirectlyIrreducible.isDirectlyIndecomposable (h : IsSubdirectlyIrreducible L) :
    IsDirectlyIndecomposable L := by
  obtain ⟨_, hinf⟩ := (isSubdirectlyIrreducible_iff L).mp h
  have hntL : Nontrivial L := (isSubdirectlyIrreducible_iff_filters.mp h).1
  refine ⟨hntL, fun θ₁ θ₂ ⟨hcap, hcomp⟩ ↦ ?_⟩
  by_cases h₁ : θ₁ = ⊥
  · subst h₁
    refine Or.inl ⟨rfl, RLCon.ext fun ⟨x, y⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩
    obtain ⟨z, hxz, hzy⟩ := RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hcomp (x, y))
    rwa [RLCon.mem_bot_iff.mp hxz]
  · by_cases h₂ : θ₂ = ⊥
    · subst h₂
      refine Or.inr ⟨RLCon.ext fun ⟨x, y⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩, rfl⟩
      obtain ⟨z, hxz, hzy⟩ := RLCon.mem_relComp_iff.mp (Set.eq_univ_iff_forall.mp hcomp (x, y))
      rwa [← RLCon.mem_bot_iff.mp hzy]
    · exfalso; apply hinf
      exact le_bot_iff.mp ((le_inf (sInf_le h₁) (sInf_le h₂)).trans_eq hcap)

end IndecomposabilityTheorems

end ResiduatedLattice

end FactorCongruencesAndIndecomposability

section KrullDimensionAndWitnesses

namespace ResiduatedLattice

/-- Krull dimension `Order.krullDim (RLPrimeSpec L) : WithBot ℕ∞` of a bounded commutative
integral residuated lattice `L`. -/
@[expose]
noncomputable def rlKrullDim (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : WithBot ℕ∞ :=
  Order.krullDim (RLPrimeSpec L)

lemma rlKrullDim_def (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : rlKrullDim L = Order.krullDim (RLPrimeSpec L) := rfl

/-- Quotient monotonicity of Krull dimension: `rlKrullDim (QuotientRL θ) ≤ rlKrullDim L`. -/
theorem rlKrullDim_le_of_quotient {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] (θ : RLCon L) :
    rlKrullDim (QuotientRL θ) ≤ rlKrullDim L :=
  Order.krullDim_le_of_orderEmbedding
    (RLPrimeSpec.comapOrderEmbeddingOfSurjective (QuotientRL.mkRLHom θ)
      (QuotientRL.mkRLHom_surjective θ))

/-- On `Bool`, `⊥` is the unique prime filter. -/
theorem rlPrimeSpec_bool_unique (P : RLPrimeSpec Bool) :
    P = ⟨⊥, ⟨RLFilter.isProper_bot, fun x y h ↦ by
      cases x <;> cases y
      · exact absurd (RLFilter.mem_bot_iff_eq_one.mp h) (by decide)
      · exact Or.inr (RLFilter.mem_bot_iff_eq_one.mpr rfl)
      · exact Or.inl (RLFilter.mem_bot_iff_eq_one.mpr rfl)
      · exact Or.inl (RLFilter.mem_bot_iff_eq_one.mpr rfl)⟩⟩ := by
  ext b; cases b
  · exact ⟨fun h ↦ (P.isPrime'.bot_notMem h).elim,
      fun h ↦ absurd (RLFilter.mem_bot_iff_eq_one.mp h) (by decide)⟩
  · exact ⟨fun _ ↦ RLFilter.mem_bot_iff_eq_one.mpr rfl, fun _ ↦ P.toRLFilter.one_mem⟩

/-- `Bool` is subdirectly irreducible (hence directly indecomposable). -/
theorem isSubdirectlyIrreducible_bool : IsSubdirectlyIrreducible Bool := by
  rw [isSubdirectlyIrreducible_iff_filters]
  refine ⟨inferInstance, ?_⟩
  have hset : {F : RLFilter Bool | F ≠ ⊥} = {⊤} := by
    ext F; simp only [Set.mem_singleton_iff]
    refine ⟨fun hne ↦ ?_, fun htop ↦ ?_⟩
    · by_contra hnot
      obtain ⟨P, hP, hFP⟩ := (RLFilter.isProper_iff.mpr hnot).exists_isPrime_ge
      have hPbot : P = ⊥ := congrArg RLPrimeSpec.toRLFilter (rlPrimeSpec_bool_unique ⟨P, hP⟩)
      exact hne (le_bot_iff.mp (hPbot ▸ hFP))
    · subst htop; exact RLFilter.isProper_bot.symm
  rw [hset, sInf_singleton]
  exact RLFilter.isProper_bot.symm

/-- `Bool × Bool` is not directly indecomposable (witnessed by `(true, false)` and
`(false, true)`). -/
theorem not_isDirectlyIndecomposable_bool_prod_bool :
    ¬ IsDirectlyIndecomposable (Bool × Bool) := by
  rw [isDirectlyIndecomposable_iff]; rintro ⟨_, h⟩
  have hcomp : IsComplementedIdempotent ((true, false) : Bool × Bool) :=
    ⟨(false, true), by decide, by decide⟩
  rcases h (true, false) hcomp with hbot | htop
  · exact absurd hbot (by decide)
  · exact absurd htop (by decide)

/-- Exact Krull dimension of `Bool`: `rlKrullDim Bool = 0`. -/
@[simp] theorem rlKrullDim_bool : rlKrullDim Bool = 0 := by
  have : Subsingleton (RLPrimeSpec Bool) :=
    ⟨fun P Q ↦ (rlPrimeSpec_bool_unique P).trans (rlPrimeSpec_bool_unique Q).symm⟩
  exact le_antisymm Order.krullDim_nonpos_of_subsingleton Order.krullDim_nonneg

/-- Upper-ray filter `{x : Godel α | a ≤ x.val}` on `Godel α`. -/
@[expose]
def godelUpperFilter {α : Type*} [LinearOrder α] [BoundedOrder α] (a : α) :
    RLFilter (Godel α) where
  val := {x : Godel α | a ≤ x.val}
  property := ⟨le_top, fun _ _ hx hxy ↦ hx.trans hxy,
    fun x y hx hy ↦ by
      change a ≤ (x ⊓ y).val
      change a ≤ x.val at hx; change a ≤ y.val at hy
      have hxy : x ⊓ y = min x y := rfl
      rw [hxy]
      exact le_min (show (⟨a⟩ : Godel α) ≤ x from hx) (show (⟨a⟩ : Godel α) ≤ y from hy),
    fun x y hx hy ↦ by
      change a ≤ (x * y).val
      rw [Godel.val_mul]; exact le_inf hx hy⟩

@[simp, grind =] lemma mem_godelUpperFilter_iff {α : Type*} [LinearOrder α] [BoundedOrder α]
    {a : α} {x : Godel α} : x ∈ godelUpperFilter a ↔ a ≤ x.val := Iff.rfl

/-- `godelUpperFilter a` is prime whenever `⊥ < a`. -/
theorem isPrime_godelUpperFilter {α : Type*} [LinearOrder α] [BoundedOrder α] {a : α}
    (ha : ⊥ < a) : (godelUpperFilter a).IsPrime :=
  ⟨RLFilter.isProper_iff_bot_notMem.mpr (not_le_of_gt ha), fun x y hxy ↦ by
    rw [mem_godelUpperFilter_iff] at hxy
    have hsup : x ⊔ y = max x y := rfl
    rw [hsup] at hxy
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle] at hxy; exact Or.inr hxy
    · rw [max_eq_left hle] at hxy; exact Or.inl hxy⟩

/-- Order isomorphism `(Fin (n + 1))ᵒᵈ ≃o RLPrimeSpec (Godel (Fin (n + 2)))` sending `i` to the
prime filter generated by `i.succ`. -/
@[expose]
noncomputable def godelFinPrimeSpecOrderIso (n : ℕ) :
    (Fin (n + 1))ᵒᵈ ≃o RLPrimeSpec (Godel (Fin (n + 2))) := by
  classical
  refine
    { toFun := fun i ↦ ⟨godelUpperFilter (OrderDual.ofDual i).succ,
        isPrime_godelUpperFilter (Nat.zero_lt_succ (OrderDual.ofDual i).val)⟩
      invFun := fun P ↦ OrderDual.toDual <|
        have hne : (Finset.univ.filter fun j : Fin (n + 1) ↦
            (⟨j.succ⟩ : Godel (Fin (n + 2))) ∈ P.toRLFilter).Nonempty :=
          ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have htop : (⟨Fin.last (n + 1)⟩ : Godel (Fin (n + 2))) = 1 := rfl
            simpa [Fin.succ_last] using (htop ▸ P.toRLFilter.one_mem)⟩⟩
        Finset.min' (Finset.univ.filter fun j : Fin (n + 1) ↦
          (⟨j.succ⟩ : Godel (Fin (n + 2))) ∈ P.toRLFilter) hne
      left_inv := fun i ↦ ?_
      right_inv := fun P ↦ ?_
      map_rel_iff' := fun {i₁ i₂} ↦ ?_ }
  · apply OrderDual.ofDual.injective
    dsimp only [OrderDual.ofDual_toDual]
    apply le_antisymm
    · exact Finset.min'_le
        (Finset.univ.filter fun j : Fin (n + 1) ↦
          (⟨j.succ⟩ : Godel (Fin (n + 2))) ∈ godelUpperFilter (OrderDual.ofDual i).succ)
        (OrderDual.ofDual i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_godelUpperFilter_iff.mpr le_rfl⟩)
    · refine Finset.le_min' _ _ _ fun j hj ↦ ?_
      have hj' : (⟨j.succ⟩ : Godel (Fin (n + 2))) ∈ godelUpperFilter (OrderDual.ofDual i).succ :=
        (Finset.mem_filter.mp hj).2
      exact Fin.succ_le_succ_iff.mp (mem_godelUpperFilter_iff.mp hj')
  · ext ⟨k⟩
    change (⟨k⟩ : Godel (Fin (n + 2))) ∈ godelUpperFilter _ ↔
      (⟨k⟩ : Godel (Fin (n + 2))) ∈ P.toRLFilter
    rw [mem_godelUpperFilter_iff, OrderDual.ofDual_toDual]
    set S := Finset.univ.filter fun j : Fin (n + 1) ↦
      (⟨j.succ⟩ : Godel (Fin (n + 2))) ∈ P.toRLFilter
    have hSne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have htop : (⟨Fin.last (n + 1)⟩ : Godel (Fin (n + 2))) = 1 := rfl
      simpa [Fin.succ_last] using (htop ▸ P.toRLFilter.one_mem)⟩⟩
    have hm_mem : (⟨(S.min' hSne).succ⟩ : Godel (Fin (n + 2))) ∈ P.toRLFilter :=
      (Finset.mem_filter.mp (S.min'_mem hSne)).2
    refine ⟨fun hle ↦ P.toRLFilter.mem_of_le hm_mem hle, fun hk ↦ ?_⟩
    cases k using Fin.cases with
    | zero => exact (P.isPrime'.bot_notMem hk).elim
    | succ j =>
      exact Fin.succ_le_succ_iff.mpr (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk⟩))
  · refine ⟨fun h ↦ ?_, fun h x hx ↦ (Fin.succ_le_succ_iff.mpr h).trans hx⟩
    have hmem : (⟨(OrderDual.ofDual i₁).succ⟩ : Godel (Fin (n + 2))) ∈
        godelUpperFilter (OrderDual.ofDual i₂).succ :=
      h (mem_godelUpperFilter_iff.mpr le_rfl)
    exact Fin.succ_le_succ_iff.mp (mem_godelUpperFilter_iff.mp hmem)

/-- Exact Krull dimension of finite Gödel chains: `rlKrullDim (Godel (Fin (n + 2))) = n`. -/
theorem rlKrullDim_godel_fin (n : ℕ) : rlKrullDim (Godel (Fin (n + 2))) = n := by
  rw [rlKrullDim, ← Order.krullDim_eq_of_orderIso (godelFinPrimeSpecOrderIso n),
    Order.krullDim_orderDual]
  induction n with
  | zero =>
    have : Subsingleton (Fin 1) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact le_antisymm Order.krullDim_nonpos_of_subsingleton Order.krullDim_nonneg
  | succ m ih =>
    have iso : Fin (m + 2) ≃o WithTop (Fin (m + 1)) :=
      { toFun := fun i ↦ if h : i = Fin.last (m + 1) then ⊤ else ↑(i.castPred h)
        invFun := fun x ↦ match x with | ⊤ => Fin.last (m + 1) | (j : Fin (m + 1)) => j.castSucc
        left_inv := fun i ↦ by
          by_cases h : i = Fin.last (m + 1)
          · simp [h]
          · simp [h]
        right_inv := fun x ↦ by
          cases x with
          | top => simp
          | coe j => simp [Fin.castSucc_ne_last]
        map_rel_iff' := fun {a b} ↦ by
          by_cases ha : a = Fin.last (m + 1) <;> by_cases hb : b = Fin.last (m + 1)
          · simp [ha, hb]
          · simp [ha, hb, eq_comm]
          · simp [ha, hb, Fin.le_last]
          · simp [ha, hb] }
    rw [Order.krullDim_eq_of_orderIso iso, Order.krullDim_withTop, ih]
    norm_cast

/-- Exact Krull dimension of the infinite Gödel chain `Godel (WithTop ℕ)`:
`rlKrullDim (Godel (WithTop ℕ)) = ⊤`. -/
theorem rlKrullDim_godel_withTop_nat : rlKrullDim (Godel (WithTop ℕ)) = ⊤ := by
  let emb : ℕᵒᵈ ↪o RLPrimeSpec (Godel (WithTop ℕ)) :=
    OrderEmbedding.ofMapLEIff
      (fun n ↦ ⟨godelUpperFilter ((OrderDual.ofDual n + 1 : ℕ) : WithTop ℕ),
        isPrime_godelUpperFilter (by simp)⟩)
      fun {n₁ n₂} ↦
        ⟨fun h ↦ by
          have hm : (⟨((OrderDual.ofDual n₁ + 1 : ℕ) : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈
              godelUpperFilter ((OrderDual.ofDual n₂ + 1 : ℕ) : WithTop ℕ) :=
            h (mem_godelUpperFilter_iff.mpr le_rfl)
          exact Nat.succ_le_succ_iff.mp (WithTop.coe_le_coe.mp (mem_godelUpperFilter_iff.mp hm)),
         fun h x hx ↦ by
           change ((OrderDual.ofDual n₂ + 1 : ℕ) : WithTop ℕ) ≤ x.val
           change ((OrderDual.ofDual n₁ + 1 : ℕ) : WithTop ℕ) ≤ x.val at hx
           exact (WithTop.coe_le_coe.mpr (Nat.succ_le_succ h)).trans hx⟩
  refine top_unique ?_
  have hle := Order.krullDim_le_of_orderEmbedding emb
  rw [Order.krullDim_orderDual, Order.krullDim_nat] at hle
  exact hle

end ResiduatedLattice

end KrullDimensionAndWitnesses
