module

public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Inverse-Limit Divisibility, Profinite Vanishing, and Torsion Exactness

This module develops $S$-divisibility for additive commutative groups and its vanishing into finite
and profinite groups, Baer splitting and uniqueness of greatest divisible subgroups under
bounded-exponent quotients, Jannsen--Saito's inverse-limit divisibility criterion along
$(A / sA)_{s \in S}$, Pontryagin dual exactness and prime-to-$p$ torsion permanence,
projection-formula transfer of finite perfect pairings, and four-lemma cokernel injectivity.

## Main declarations
- `AddCommGroup.IsSetDivisible`, `MonoidHom.eq_one_of_isDivisible_of_profinite`,
  `AddMonoidHom.eq_zero_of_isDivisible_of_profinite`: $S$-divisibility and profinite vanishing.
- `AddSubgroup.le_of_isDivisible_of_nsmul_quotient_eq_zero`,
  `AddSubgroup.isDivisible_and_maximal_map_of_nsmul_coker`, `AddMonoidHom.cokerMapLeft`,
  `AddMonoidHom.cokerMapRight`, `AddMonoidHom.exact_cokerMap`,
  `AddSubgroup.isDivisible_and_isAddTorsion_iSup_map`: Baer splitting, greatest divisible subgroup
  uniqueness, composition-cokernel exactness, and family-union divisibility.
- `AddCommGroup.nsmulRange`, `AddCommGroup.ModNsmulInvLimit`, `AddCommGroup.toModNsmulInvLimit`,
  `AddCommGroup.exists_mem_ker_toModNsmulInvLimit_nsmul_eq`,
  `AddCommGroup.isSetDivisible_ker_toModNsmulInvLimit`,
  `AddCommGroup.isDivisible_and_maximal_ker_toModNsmulInvLimit_pos`: Jannsen--Saito's inverse-limit
  divisibility theorem and commutative-diagram chases.
- `AddCircle.instIsDivisible`, `CommGroup.primeToPTorsion`, `AddCommGroup.primeToPTorsion`,
  `CommGroup.torsionEquivPrimaryProdPrimeToP`, `AddCommGroup.torsionEquivPrimaryProdPrimeToP`,
  `Function.bijective_of_surjective_of_exists_injective`,
  `AddCommGroup.homZModEquivCharacterModule`,
  `AddCommGroup.bijective_pairing_of_projection_formula_zmod`,
  `AddMonoidHom.existsUnique_cokerLift_and_injective`: `AddCircle` divisibility, character-module
  contravariant exactness, prime-to-$p$ torsion exactness and primary splitting, finite pigeonhole
  bijectivity, projection-formula pairing perfection, and four-lemma cokernel injectivity.

## References

* Rahul Gupta, Jitendra Rathore, *Torsion in abelian fundamental group and its application*,
  arXiv:2501.03431 (2025) (source licensed under CC BY 4.0).
-/
open scoped DirectSum

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

/-! ### $S$-Divisibility and Divisible-to-Profinite Vanishing -/
section SetDivisibleAndProfiniteVanishing
namespace AddCommGroup
/-- `A` is *$S$-divisible* if `n • ·` is surjective on `A` for all positive `n ∈ S`. -/
def IsSetDivisible (S : Set ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  ∀ n ∈ S, 0 < n → Function.Surjective (nsmulAddMonoidHom n : A →+ A)

/-- Definitional unfolding of `AddCommGroup.IsSetDivisible`. -/
lemma isSetDivisible_def (S : Set ℕ) (A : Type*) [AddCommGroup A] :
    IsSetDivisible S A = ∀ n ∈ S, 0 < n → Function.Surjective (nsmulAddMonoidHom n : A →+ A) := rfl

/-- Elementwise characterization of `AddCommGroup.IsSetDivisible S A`. -/
@[simp, grind =] theorem isSetDivisible_iff {S : Set ℕ} {A : Type*} [AddCommGroup A] :
    IsSetDivisible S A ↔ ∀ n ∈ S, 0 < n → ∀ x : A, ∃ y : A, n • y = x := by
  simp only [IsSetDivisible, Function.Surjective, nsmulAddMonoidHom_apply]

/-- Every additive commutative group is `∅`-divisible. -/
theorem isSetDivisible_empty (A : Type*) [AddCommGroup A] : IsSetDivisible ∅ A := by simp

/-- Every additive commutative group is `{0}`-divisible. -/
theorem isSetDivisible_singleton_zero (A : Type*) [AddCommGroup A] :
    IsSetDivisible {0} A := by simp

/-- Antitonicity of `AddCommGroup.IsSetDivisible` in `S`. -/
theorem IsSetDivisible.anti {S T : Set ℕ} {A : Type*} [AddCommGroup A]
    (hST : S ⊆ T) (hT : IsSetDivisible T A) : IsSetDivisible S A :=
  fun n hn hp ↦ hT n (hST hn) hp

/-- `{n : ℕ | 0 < n}`-divisibility is equivalent to `PaperLib.AddCommGroup.IsDivisible`. -/
@[grind =] theorem isSetDivisible_pos_iff_isDivisible (A : Type*) [AddCommGroup A] :
    IsSetDivisible {n : ℕ | 0 < n} A ↔ IsDivisible A := by
  rw [isSetDivisible_iff, isDivisible_iff]
  exact ⟨fun h x n hn ↦ h n hn hn x, fun h n _ hn x ↦ h x n hn⟩

/-- `Set.univ`-divisibility is equivalent to `PaperLib.AddCommGroup.IsDivisible`. -/
@[grind =] theorem isSetDivisible_univ_iff_isDivisible (A : Type*) [AddCommGroup A] :
    IsSetDivisible Set.univ A ↔ IsDivisible A := by
  rw [isSetDivisible_iff, isDivisible_iff]
  exact ⟨fun h x n hn ↦ h n trivial hn x, fun h n _ hn x ↦ h x n hn⟩

/-- Every `PaperLib.AddCommGroup.IsDivisible` group is `S`-divisible for any `S : Set ℕ`. -/
theorem IsDivisible.isSetDivisible (S : Set ℕ) (A : Type*) [AddCommGroup A] [hA : IsDivisible A] :
    IsSetDivisible S A := ((isSetDivisible_univ_iff_isDivisible A).mpr hA).anti (Set.subset_univ S)

/-- `IsSetDivisible S` descends along surjective additive homomorphisms. -/
theorem IsSetDivisible.of_surjective {S : Set ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsSetDivisible S A) (f : A →+ B) (hf : Function.Surjective f) : IsSetDivisible S B := by
  rw [isSetDivisible_iff] at hA ⊢; intro n hn hp b; obtain ⟨a, rfl⟩ := hf b
  obtain ⟨a', rfl⟩ := hA n hn hp a; exact ⟨f a', (map_nsmul f n a').symm⟩

/-- Quotients of `S`-divisible additive commutative groups are `S`-divisible. -/
theorem IsSetDivisible.quotient {S : Set ℕ} {A : Type*} [AddCommGroup A]
    (hA : IsSetDivisible S A) (H : AddSubgroup A) : IsSetDivisible S (A ⧸ H) :=
  hA.of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)

/-- Indexed products of `S`-divisible additive commutative groups are `S`-divisible. -/
theorem IsSetDivisible.pi {S : Set ℕ} {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (hA : ∀ i, IsSetDivisible S (A i)) : IsSetDivisible S (∀ i, A i) := by
  rw [isSetDivisible_iff]; intro n hn hp x
  choose y hy using fun i ↦ isSetDivisible_iff.mp (hA i) n hn hp (x i); exact ⟨y, funext hy⟩

/-- Binary products of `S`-divisible additive commutative groups are `S`-divisible. -/
theorem IsSetDivisible.prod {S : Set ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsSetDivisible S A) (hB : IsSetDivisible S B) : IsSetDivisible S (A × B) := by
  rw [isSetDivisible_iff] at hA hB ⊢; rintro n hn hp ⟨a, b⟩
  obtain ⟨a', rfl⟩ := hA n hn hp a; obtain ⟨b', rfl⟩ := hB n hn hp b; exact ⟨(a', b'), rfl⟩

/-- Image `H.map f` of an `S`-divisible additive subgroup `H` is `S`-divisible. -/
theorem IsSetDivisible.map {S : Set ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {H : AddSubgroup A} (hH : IsSetDivisible S H) (f : A →+ B) : IsSetDivisible S (H.map f) := by
  let g : H →+ H.map f :=
    { toFun := fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val) }
  exact hH.of_surjective g fun ⟨_, x, hx, hfx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hfx⟩

/-- Supremum `⨆ i, (D i).map (φ i)` of images of `S`-divisible subgroups is `S`-divisible. -/
theorem IsSetDivisible.iSup_map {S : Set ℕ} {ι : Type*} {V : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (V i)] [AddCommGroup W] (φ : ∀ i, V i →+ W)
    (D : ∀ i, AddSubgroup (V i)) (hD : ∀ i, IsSetDivisible S (D i)) :
    IsSetDivisible S (⨆ i, (D i).map (φ i) : AddSubgroup W) := by
  let Dsup : AddSubgroup W := ⨆ i, (D i).map (φ i)
  rw [isSetDivisible_iff]; intro n hn hp ⟨w, hw⟩
  suffices hmem : ∃ z ∈ Dsup, n • z = w from let ⟨z, hz, hzw⟩ := hmem; ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  refine AddSubgroup.iSup_induction (fun i ↦ (D i).map (φ i))
    (C := fun x ↦ ∃ z ∈ Dsup, n • z = x) hw ?_ ⟨0, Dsup.zero_mem, nsmul_zero n⟩ ?_
  · rintro i _ ⟨x, hx, rfl⟩; obtain ⟨⟨y, hy⟩, hyx⟩ := isSetDivisible_iff.mp (hD i) n hn hp ⟨x, hx⟩
    exact ⟨φ i y, AddSubgroup.mem_iSup_of_mem i ⟨y, hy, rfl⟩,
      (map_nsmul (φ i) n y).symm.trans (congrArg (fun t : D i ↦ φ i t.val) hyx)⟩
  · rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    exact ⟨z₁ + z₂, Dsup.add_mem hz₁ hz₂, nsmul_add z₁ z₂ n⟩

/-- Image `H.map f` of a divisible additive subgroup `H` is divisible. -/
instance instIsDivisibleMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (H : AddSubgroup A)
    [PaperLib.AddCommGroup.IsDivisible H] (f : A →+ B) : PaperLib.AddCommGroup.IsDivisible (H.map
      f) :=
  (isSetDivisible_univ_iff_isDivisible _).mp ((IsDivisible.isSetDivisible Set.univ H).map f)

/-- Supremum `⨆ i, (D i).map (φ i)` of images of divisible subgroups is divisible. -/
instance instIsDivisibleISupMap {ι : Type*} {V : ι → Type*} {W : Type*} [∀ i, AddCommGroup (V i)]
    [AddCommGroup W] (φ : ∀ i, V i →+ W) (D : ∀ i, AddSubgroup (V i))
    [∀ i, PaperLib.AddCommGroup.IsDivisible (D i)] :
    PaperLib.AddCommGroup.IsDivisible (⨆ i, (D i).map (φ i) : AddSubgroup W) :=
  (isSetDivisible_univ_iff_isDivisible _).mp
    (IsSetDivisible.iSup_map φ D fun i ↦ IsDivisible.isSetDivisible Set.univ (D i))
end AddCommGroup

/-- Any `f : D →+ Q` from an `S`-divisible group `D` to finite `Q` with `Nat.card Q ∈ S` is `0`. -/
theorem AddMonoidHom.eq_zero_of_isSetDivisible_of_natCard_mem {S : Set ℕ} {D Q : Type*}
    [AddCommGroup D] [AddGroup Q] [Finite Q] (hD : AddCommGroup.IsSetDivisible S D)
    (hcard : Nat.card Q ∈ S) (f : D →+ Q) : f = 0 := by
  ext x; obtain ⟨y, rfl⟩ := AddCommGroup.isSetDivisible_iff.mp hD (Nat.card Q) hcard Nat.card_pos x
  rw [map_nsmul, card_nsmul_eq_zero', AddMonoidHom.zero_apply]

/-- Every additive homomorphism from a divisible abelian group to a finite additive group is `0`. -/
theorem AddMonoidHom.eq_zero_of_isDivisible_of_finite {D Q : Type*} [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] [AddGroup Q] [Finite Q] (f : D →+ Q) : f = 0 :=
  f.eq_zero_of_isSetDivisible_of_natCard_mem
    (AddCommGroup.IsDivisible.isSetDivisible Set.univ D) trivial

/-- `D →+ Q` is a subsingleton when `D` is divisible and `Q` is finite. -/
theorem AddMonoidHom.subsingleton_of_isDivisible_of_finite (D Q : Type*) [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] [AddCommGroup Q] [Finite Q] : Subsingleton (D →+ Q) :=
  ⟨fun f g ↦ (f.eq_zero_of_isDivisible_of_finite).trans (g.eq_zero_of_isDivisible_of_finite).symm⟩

/-- Any `f : Multiplicative D →* Q` from `S`-divisible `D` to finite `Q` (`|Q| ∈ S`) is `1`. -/
theorem MonoidHom.eq_one_of_isSetDivisible_of_natCard_mem {S : Set ℕ} {D Q : Type*}
    [AddCommGroup D] [Group Q] [Finite Q] (hD : AddCommGroup.IsSetDivisible S D)
    (hcard : Nat.card Q ∈ S) (f : Multiplicative D →* Q) : f = 1 := MonoidHom.ext fun x ↦ by
  obtain ⟨y, hy⟩ :=
    AddCommGroup.isSetDivisible_iff.mp hD (Nat.card Q) hcard Nat.card_pos (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd y ^ Nat.card Q := by rw [← ofAdd_nsmul, hy, ofAdd_toAdd]
  rw [hx, map_pow, pow_card_eq_one', MonoidHom.one_apply]

/-- Every homomorphism from `Multiplicative D` (`D` divisible) to a finite group is trivial. -/
theorem MonoidHom.eq_one_of_isDivisible_of_finite {D Q : Type*} [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] [Group Q] [Finite Q] (f : Multiplicative D →* Q) : f = 1
      :=
  f.eq_one_of_isSetDivisible_of_natCard_mem
    (AddCommGroup.IsDivisible.isSetDivisible Set.univ D) trivial

/-- Every `f : Multiplicative D →* G` from `S`-divisible `D` into a profinite group `G` whose open
normal quotients have order in `S` is trivial. -/
theorem MonoidHom.eq_one_of_isSetDivisible_of_profinite {S : Set ℕ} {D G : Type*} [AddCommGroup D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hD : AddCommGroup.IsSetDivisible S D)
    (hG : ∀ U : OpenNormalSubgroup G, Nat.card (G ⧸ U.toSubgroup) ∈ S)
    (f : Multiplicative D →* G) : f = 1 := MonoidHom.ext fun x ↦ by
  rw [MonoidHom.one_apply, ← Subgroup.mem_bot, ← Subgroup.iInf_openNormalSubgroup_eq_bot,
    Subgroup.mem_iInf]; intro U
  have hq : (QuotientGroup.mk' U.toSubgroup).comp f = 1 :=
    MonoidHom.eq_one_of_isSetDivisible_of_natCard_mem hD (hG U) _
  exact (QuotientGroup.eq_one_iff (f x)).mp (DFunLike.congr_fun hq x)

/-- Every homomorphism from `Multiplicative D` (`D` divisible) into a profinite group is `1`. -/
theorem MonoidHom.eq_one_of_isDivisible_of_profinite {D G : Type*} [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (f : Multiplicative D →* G) : f = 1 :=
  f.eq_one_of_isSetDivisible_of_profinite
    (AddCommGroup.IsDivisible.isSetDivisible Set.univ D) (fun _ ↦ trivial)

/-- Every `f : D →+ P` from `S`-divisible `D` into a profinite additive group `P` whose open normal
quotients have order in `S` vanishes. -/
theorem AddMonoidHom.eq_zero_of_isSetDivisible_of_profinite {S : Set ℕ} {D P : Type*}
    [AddCommGroup D] [AddGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (hD : AddCommGroup.IsSetDivisible S D)
    (hP : ∀ U : OpenNormalSubgroup (Multiplicative P),
      Nat.card (Multiplicative P ⧸ U.toSubgroup) ∈ S) (f : D →+ P) : f = 0 := by
  have hm := MonoidHom.eq_one_of_isSetDivisible_of_profinite hD hP (AddMonoidHom.toMultiplicative f)
  ext x; exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hm (Multiplicative.ofAdd x))

/-- Every additive homomorphism from a divisible group to a profinite additive group is `0`. -/
theorem AddMonoidHom.eq_zero_of_isDivisible_of_profinite {D P : Type*} [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] [AddGroup P] [TopologicalSpace P] [IsTopologicalAddGroup
      P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (f : D →+ P) : f = 0 :=
  f.eq_zero_of_isSetDivisible_of_profinite
    (AddCommGroup.IsDivisible.isSetDivisible Set.univ D) (fun _ ↦ trivial)

/-- `D →+ P` is a subsingleton when `D` is divisible and `P` is a profinite additive group. -/
theorem AddMonoidHom.subsingleton_of_isDivisible_of_profinite (D P : Type*) [AddCommGroup D]
    [PaperLib.AddCommGroup.IsDivisible D] [AddCommGroup P] [TopologicalSpace P]
      [IsTopologicalAddGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] : Subsingleton (D →+ P) :=
  ⟨fun f g ↦ (f.eq_zero_of_isDivisible_of_profinite).trans
    (g.eq_zero_of_isDivisible_of_profinite).symm⟩
end SetDivisibleAndProfiniteVanishing

/-! ### Baer Divisible-by-Torsion Splitting, Bounded-Exponent Transfer, and Cokernel Exactness -/
section BaerBoundedExponentAndCokernels
/-- A divisible additive commutative group annihilated by `m > 0` is a subsingleton. -/
theorem AddCommGroup.subsingleton_of_isDivisible_of_nsmul_eq_zero {D : Type*} [AddCommGroup D]
    [hD : PaperLib.AddCommGroup.IsDivisible D] {m : ℕ} (hm : 0 < m) (hkill : ∀ x : D, m • x = 0) :
    Subsingleton D := Subsingleton.intro fun x y ↦ by
  obtain ⟨u, rfl⟩ := (PaperLib.AddCommGroup.isDivisible_iff D).mp hD x m hm
  obtain ⟨v, rfl⟩ := (PaperLib.AddCommGroup.isDivisible_iff D).mp hD y m hm; rw [hkill u, hkill v]

namespace AddSubgroup
/-- If `V ⧸ D` is annihilated by `m > 0`, then `D` contains every divisible subgroup `D' ≤ V`. -/
theorem le_of_isDivisible_of_nsmul_quotient_eq_zero {V : Type*} [AddCommGroup V] {D : AddSubgroup V}
    {m : ℕ} (hm : 0 < m) (hkill : ∀ q : V ⧸ D, m • q = 0) (D' : AddSubgroup V)
    (hD' : PaperLib.AddCommGroup.IsDivisible D') : D' ≤ D := fun x hx ↦ by
  obtain ⟨⟨y, _⟩, hyx⟩ := (PaperLib.AddCommGroup.isDivisible_iff D').mp hD' ⟨x, hx⟩ m hm
  have hxy : m • y = x := congrArg Subtype.val hyx
  rw [← QuotientAddGroup.eq_zero_iff, ← hxy, QuotientAddGroup.mk_nsmul]
  exact hkill (QuotientAddGroup.mk y)

/-- Two divisible subgroups of `V` whose quotients have positive exponents coincide. -/
theorem eq_of_isDivisible_of_nsmul_quotient_eq_zero {V : Type*} [AddCommGroup V]
    {D₁ D₂ : AddSubgroup V} [h₁ : PaperLib.AddCommGroup.IsDivisible D₁] [h₂ :
      PaperLib.AddCommGroup.IsDivisible D₂]
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hk₁ : ∀ q : V ⧸ D₁, m₁ • q = 0) (hk₂ : ∀ q : V ⧸ D₂, m₂ • q = 0) : D₁ = D₂ :=
  le_antisymm (le_of_isDivisible_of_nsmul_quotient_eq_zero hm₂ hk₂ D₁ h₁)
    (le_of_isDivisible_of_nsmul_quotient_eq_zero hm₁ hk₁ D₂ h₂)

/-- Baer splitting and greatest-divisible-subgroup characterization when `V ⧸ D` has `m > 0`
exponent. -/
theorem divisibleSplitting_of_nsmul_quotient_eq_zero {V : Type*} [AddCommGroup V]
    (D : AddSubgroup V) [PaperLib.AddCommGroup.IsDivisible D] {m : ℕ} (hm : 0 < m)
    (hkill : ∀ q : V ⧸ D, m • q = 0) :
    (∀ D' : AddSubgroup V, PaperLib.AddCommGroup.IsDivisible D' → D' ≤ D) ∧
      Nonempty (V ≃+ D × (V ⧸ D)) ∧ ∀ q : V ⧸ D, m • q = 0 :=
  ⟨le_of_isDivisible_of_nsmul_quotient_eq_zero hm hkill, ⟨D.divisibleProdQuotientEquiv⟩, hkill⟩

/-- Baer splitting `V ≃+ D × (V ⧸ D)` when `D ≤ V` is divisible and `V ⧸ D` is torsion. -/
theorem divisibleSplitting_of_isAddTorsion_quotient {V : Type*} [AddCommGroup V]
    (D : AddSubgroup V) [hD : PaperLib.AddCommGroup.IsDivisible D] (htor : IsAddTorsion (V ⧸ D)) :
    PaperLib.AddCommGroup.IsDivisible D ∧ IsAddTorsion (V ⧸ D) ∧ Nonempty (V ≃+ D × (V ⧸ D)) :=
  ⟨hD, htor, ⟨D.divisibleProdQuotientEquiv⟩⟩

/-- Transfer of divisibility, bounded quotient exponent `n₁ * n₂`, and greatest divisible subgroup
uniqueness along `f : A →+ B` when `n₁ • B ⊆ f.range` (`0 < n₁`) and `n₂ • A ⊆ D'` (`0 < n₂`). -/
theorem isDivisible_and_maximal_map_of_nsmul_coker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hcoker : ∀ b : B, n₁ • b ∈ f.range)
    (D' : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible D'] (hD' : ∀ a : A, n₂ • a ∈ D') :
    PaperLib.AddCommGroup.IsDivisible (D'.map f) ∧ 0 < n₁ * n₂ ∧ (∀ b : B, (n₁ * n₂) • b ∈ D'.map
      f) ∧
      (∀ E : AddSubgroup B, PaperLib.AddCommGroup.IsDivisible E → E ≤ D'.map f) := by
  have hmem : ∀ b : B, (n₁ * n₂) • b ∈ D'.map f := fun b ↦
    let ⟨a, ha⟩ := hcoker b; ⟨n₂ • a, hD' a, by rw [map_nsmul, ha, mul_comm, mul_nsmul']⟩
  have hkill : ∀ q : B ⧸ D'.map f, (n₁ * n₂) • q = 0 := fun q ↦ by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hmem b)
  exact ⟨inferInstance, Nat.mul_pos hn₁ hn₂, hmem,
    le_of_isDivisible_of_nsmul_quotient_eq_zero (Nat.mul_pos hn₁ hn₂) hkill⟩

/-- Transfer of divisibility and torsion quotient along `f : A →+ B` when `B ⧸ f.range` and
`A ⧸ D'` are torsion. -/
theorem isDivisible_and_isAddTorsion_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hcoker : IsAddTorsion (B ⧸ f.range))
    (D' : AddSubgroup A) [PaperLib.AddCommGroup.IsDivisible D'] (hD' : IsAddTorsion (A ⧸ D')) :
    PaperLib.AddCommGroup.IsDivisible (D'.map f) ∧ IsAddTorsion (B ⧸ D'.map f) := by
  refine ⟨inferInstance, fun q ↦ ?_⟩; obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨n₁, hn₁, hb₁⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hcoker (QuotientAddGroup.mk b))
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hb₁; obtain ⟨a, ha⟩ := hb₁
  obtain ⟨n₂, hn₂, ha₂⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hD' (QuotientAddGroup.mk a))
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at ha₂
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n₂ * n₁, Nat.mul_pos hn₂ hn₁, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_nsmul', ← ha]
  exact ⟨n₂ • a, ha₂, map_nsmul f n₂ a⟩
end AddSubgroup

namespace AddMonoidHom
/-- Induced homomorphism `(Y ⧸ ψ'.range) →+ (Z ⧸ (ψ.comp ψ').range)` for `X →+ Y →+ Z`. -/
def cokerMapLeft {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (ψ' : X →+ Y) (ψ : Y →+ Z) : (Y ⧸ ψ'.range) →+ (Z ⧸ (ψ.comp ψ').range) :=
  QuotientAddGroup.lift ψ'.range ((QuotientAddGroup.mk' (ψ.comp ψ').range).comp ψ) <| by
    rintro _ ⟨x, rfl⟩; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

/-- Evaluation of `AddMonoidHom.cokerMapLeft` on a coset `QuotientAddGroup.mk y`. -/
@[simp, grind =] theorem cokerMapLeft_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (ψ' : X →+ Y) (ψ : Y →+ Z) (y : Y) :
    cokerMapLeft ψ' ψ (QuotientAddGroup.mk y) = QuotientAddGroup.mk (ψ y) := rfl

/-- Canonical quotient homomorphism `(Z ⧸ (ψ.comp ψ').range) →+ (Z ⧸ ψ.range)`. -/
def cokerMapRight {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (ψ' : X →+ Y) (ψ : Y →+ Z) : (Z ⧸ (ψ.comp ψ').range) →+ (Z ⧸ ψ.range) :=
  QuotientAddGroup.lift (ψ.comp ψ').range (QuotientAddGroup.mk' ψ.range) <| by
    rintro _ ⟨x, rfl⟩; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨ψ' x, rfl⟩

/-- Evaluation of `AddMonoidHom.cokerMapRight` on a coset `QuotientAddGroup.mk z`. -/
@[simp, grind =] theorem cokerMapRight_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (ψ' : X →+ Y) (ψ : Y →+ Z) (z : Z) :
    cokerMapRight ψ' ψ (QuotientAddGroup.mk z) = QuotientAddGroup.mk z := rfl

/-- `AddMonoidHom.cokerMapRight ψ' ψ` is surjective. -/
theorem surjective_cokerMapRight {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (ψ' : X →+ Y) (ψ : Y →+ Z) : Function.Surjective (cokerMapRight ψ' ψ) := fun q ↦
  let ⟨z, hz⟩ := QuotientAddGroup.mk_surjective q; ⟨QuotientAddGroup.mk z, hz⟩

/-- Exactness of `(Y ⧸ ψ'.range) →+ (Z ⧸ (ψ.comp ψ').range) →+ (Z ⧸ ψ.range)`. -/
theorem exact_cokerMap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (ψ' : X →+ Y) (ψ : Y →+ Z) : Function.Exact (cokerMapLeft ψ' ψ) (cokerMapRight ψ' ψ) := by
  intro q; obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [cokerMapRight_mk, QuotientAddGroup.eq_zero_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨QuotientAddGroup.mk y, by rw [cokerMapLeft_mk, hy]⟩, fun ⟨q', hq'⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q'
  rw [cokerMapLeft_mk, QuotientAddGroup.eq] at hq'; obtain ⟨x, hx⟩ := hq'
  have hzx : z - ψ y = ψ (ψ' x) := by rw [← AddMonoidHom.comp_apply, hx, sub_eq_add_neg, add_comm]
  exact ⟨y + ψ' x, by rw [map_add, ← hzx, add_sub_cancel]⟩

/-- Bounded-exponent multiplication across `cokerMapLeft` and `cokerMapRight`. -/
theorem nsmul_coker_comp_eq_zero {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (ψ' : X →+ Y) (ψ : Y →+ Z) {e₁ e₂ : ℕ} (h₁ : ∀ u : Y ⧸ ψ'.range, e₁ • u = 0)
    (h₂ : ∀ w : Z ⧸ ψ.range, e₂ • w = 0) (v : Z ⧸ (ψ.comp ψ').range) : (e₁ * e₂) • v = 0 := by
  obtain ⟨u, hu⟩ := (exact_cokerMap ψ' ψ (e₂ • v)).mp (by rw [map_nsmul, h₂])
  rw [mul_nsmul', ← hu, ← map_nsmul, h₁ u, map_zero]

/-- Torsion permanence across `Z ⧸ (ψ.comp ψ').range` when `Y ⧸ ψ'.range` and `Z ⧸ ψ.range` are
torsion. -/
theorem isAddTorsion_coker_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (ψ' : X →+ Y) (ψ : Y →+ Z) (h₁ : IsAddTorsion (Y ⧸ ψ'.range))
    (h₂ : IsAddTorsion (Z ⧸ ψ.range)) : IsAddTorsion (Z ⧸ (ψ.comp ψ').range) := fun v ↦ by
  obtain ⟨e₂, he₂, hv₂⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h₂ (cokerMapRight ψ' ψ v))
  rw [← map_nsmul] at hv₂; obtain ⟨u, hu⟩ := (exact_cokerMap ψ' ψ (e₂ • v)).mp hv₂
  obtain ⟨e₁, he₁, hu₁⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h₁ u)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨e₁ * e₂, Nat.mul_pos he₁ he₂,
    by rw [mul_nsmul', ← hu, ← map_nsmul, hu₁, map_zero]⟩
end AddMonoidHom

/-- Family union criterion: if `(φ i : V i →+ W)` spans `W` (`⨆ i, (φ i).range = ⊤`) and each
`D i ≤ V i` is divisible with torsion quotient `V i ⧸ D i`, then `D := ⨆ i, (D i).map (φ i)` is
divisible and `W ⧸ D` is torsion. -/
theorem AddSubgroup.isDivisible_and_isAddTorsion_iSup_map {ι : Type*} {V : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (V i)] [AddCommGroup W] (φ : ∀ i, V i →+ W)
    (hspan : (⨆ i, (φ i).range : AddSubgroup W) = ⊤) (D : ∀ i, AddSubgroup (V i))
    [∀ i, PaperLib.AddCommGroup.IsDivisible (D i)] (htor : ∀ i, IsAddTorsion (V i ⧸ D i)) :
    PaperLib.AddCommGroup.IsDivisible (⨆ i, (D i).map (φ i) : AddSubgroup W) ∧
      IsAddTorsion (W ⧸ (⨆ i, (D i).map (φ i) : AddSubgroup W)) := by
  let Dsup : AddSubgroup W := ⨆ i, (D i).map (φ i)
  refine ⟨inferInstance, fun q ↦ ?_⟩; obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine AddSubgroup.iSup_induction (fun i ↦ (φ i).range)
    (C := fun x ↦ IsOfFinAddOrder (QuotientAddGroup.mk x : W ⧸ Dsup)) (hspan.symm ▸ trivial) ?_
    (by rw [QuotientAddGroup.mk_zero]; exact IsOfFinAddOrder.zero) fun x y hx hy ↦ by
      rw [QuotientAddGroup.mk_add]; exact (AddCommute.all _ _).isOfFinAddOrder_add hx hy
  rintro i _ ⟨x, rfl⟩
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor i (QuotientAddGroup.mk x))
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_iSup_of_mem i ⟨n • x, hx, map_nsmul (φ i) n x⟩
end BaerBoundedExponentAndCokernels

/-! ### Jannsen--Saito Inverse-Limit Divisibility Criterion and Commutative-Diagram Chases -/
section JannsenSaitoInvLimit
namespace AddCommGroup
/-- The image `n • A` of scalar multiplication by `n : ℕ` on an additive commutative group `A`. -/
def nsmulRange (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n : A →+ A).range

/-- Definitional unfolding of `AddCommGroup.nsmulRange`. -/
lemma nsmulRange_def (A : Type*) [AddCommGroup A] (n : ℕ) :
    nsmulRange A n = (nsmulAddMonoidHom n : A →+ A).range := rfl

/-- Membership in `AddCommGroup.nsmulRange A n`. -/
@[simp, grind =] theorem mem_nsmulRange_iff {A : Type*} [AddCommGroup A] {n : ℕ} {x : A} :
    x ∈ nsmulRange A n ↔ ∃ y : A, n • y = x := Iff.rfl

/-- Inclusion `nsmulRange A n ≤ nsmulRange A m` whenever `m ∣ n`. -/
theorem nsmulRange_le_of_dvd (A : Type*) [AddCommGroup A] {m n : ℕ} (h : m ∣ n) :
    nsmulRange A n ≤ nsmulRange A m := by
  rintro _ ⟨y, rfl⟩; obtain ⟨k, rfl⟩ := h; exact ⟨k • y, (mul_nsmul' y m k).symm⟩

/-- Transition homomorphism `(A ⧸ nsmulRange A n) →+ (A ⧸ nsmulRange A m)` when `m ∣ n`. -/
def modNsmulTransition (A : Type*) [AddCommGroup A] {m n : ℕ} (h : m ∣ n) :
    (A ⧸ nsmulRange A n) →+ (A ⧸ nsmulRange A m) :=
  QuotientAddGroup.map (nsmulRange A n) (nsmulRange A m) (AddMonoidHom.id A)
    ((nsmulRange A m).comap_id.symm ▸ nsmulRange_le_of_dvd A h)

/-- Evaluation of `AddCommGroup.modNsmulTransition` on `QuotientAddGroup.mk a`. -/
@[simp, grind =] theorem modNsmulTransition_mk (A : Type*) [AddCommGroup A] {m n : ℕ} (h : m ∣ n)
    (a : A) : modNsmulTransition A h (QuotientAddGroup.mk a) = QuotientAddGroup.mk a := rfl

/-- Inverse limit `lim_{← s ∈ S} (A ⧸ sA)` along divisibility on a submonoid `S : Submonoid ℕ`. -/
def ModNsmulInvLimit (A : Type*) [AddCommGroup A] (S : Submonoid ℕ) : AddSubgroup
    (∀ s : S, A ⧸ nsmulRange A (s : ℕ)) where
  carrier := {z | ∀ ⦃s t : S⦄ (h : (s : ℕ) ∣ (t : ℕ)), modNsmulTransition A h (z t) = z s}
  zero_mem' _ _ h := map_zero (modNsmulTransition A h)
  add_mem' {x y} hx hy s t h := by rw [Pi.add_apply, map_add, hx h, hy h, Pi.add_apply]
  neg_mem' {x} hx s t h := by rw [Pi.neg_apply, map_neg, hx h, Pi.neg_apply]

/-- Canonical homomorphism `A →+ ModNsmulInvLimit A S` sending `a ↦ (a mod sA)_{s ∈ S}`. -/
def toModNsmulInvLimit (A : Type*) [AddCommGroup A] (S : Submonoid ℕ) :
    A →+ ModNsmulInvLimit A S where
  toFun a := ⟨fun _ ↦ QuotientAddGroup.mk a, fun _ _ _ ↦ rfl⟩
  map_zero' := Subtype.ext (funext fun _ ↦ QuotientAddGroup.mk_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Coordinate evaluation of `AddCommGroup.toModNsmulInvLimit`. -/
@[simp] theorem toModNsmulInvLimit_apply_coe (A : Type*) [AddCommGroup A] (S : Submonoid ℕ) (a : A)
    (s : S) : (toModNsmulInvLimit A S a).val s = QuotientAddGroup.mk a := rfl

/-- The kernel of `toModNsmulInvLimit A S` is `⨅ s : S, nsmulRange A s`. -/
@[simp, grind =] theorem ker_toModNsmulInvLimit (A : Type*) [AddCommGroup A] (S : Submonoid ℕ) :
    (toModNsmulInvLimit A S).ker = ⨅ s : S, nsmulRange A (s : ℕ) := by
  ext x; simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, funext_iff, toModNsmulInvLimit_apply_coe,
    AddSubgroup.coe_zero, Pi.zero_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_iInf]

/-- **Jannsen--Saito's Inverse-Limit Divisibility Lemma**: if the `(m : ℕ)`-torsion of
`ModNsmulInvLimit A S` (`m : S`) is finite, then every `x ∈ (toModNsmulInvLimit A S).ker` is
`(m : ℕ)`-divisible inside `(toModNsmulInvLimit A S).ker`. -/
theorem exists_mem_ker_toModNsmulInvLimit_nsmul_eq {A : Type*} [AddCommGroup A] {S : Submonoid ℕ}
    (m : S) (hfin : Finite {z : ModNsmulInvLimit A S // (m : ℕ) • z = 0}) {x : A}
    (hx : x ∈ (toModNsmulInvLimit A S).ker) :
    ∃ y ∈ (toModNsmulInvLimit A S).ker, (m : ℕ) • y = x := by
  classical
  have hx_mem : ∀ s : S, ∃ u : A, (s : ℕ) • u = x := fun s ↦
    mem_nsmulRange_iff.mp (AddSubgroup.mem_iInf.mp ((ker_toModNsmulInvLimit A S) ▸ hx) s)
  choose u hu using fun n : S ↦ hx_mem (m * n)
  let v : S → A := fun n ↦ (n : ℕ) • u n
  have hmv : ∀ n : S, (m : ℕ) • v n = x := fun n ↦ by
    dsimp only [v]; rw [← mul_nsmul' (u n) (m : ℕ) (n : ℕ)]; exact hu n
  let z : S → ModNsmulInvLimit A S := fun n ↦ toModNsmulInvLimit A S (v n)
  have hmz : ∀ n : S, (m : ℕ) • z n = 0 := fun n ↦ by
    dsimp only [z]; rw [← map_nsmul, hmv n, AddMonoidHom.mem_ker.mp hx]
  by_cases hzero : ∃ n : S, z n = 0
  · obtain ⟨n, hn⟩ := hzero; exact ⟨v n, AddMonoidHom.mem_ker.mpr hn, hmv n⟩
  · have hnz : ∀ n : S, z n ≠ 0 := fun n hn ↦ hzero ⟨n, hn⟩
    let Tnz := {t : {w : ModNsmulInvLimit A S // (m : ℕ) • w = 0} // t.val ≠ 0}
    let _ : Fintype {w : ModNsmulInvLimit A S // (m : ℕ) • w = 0} := Fintype.ofFinite _
    let _ : Fintype Tnz := Subtype.fintype _
    have hwnz : ∀ w : Tnz, ∃ s : S, w.val.val.val s ≠ 0 := fun w ↦ by
      by_contra hall; exact w.property (Subtype.ext
          (funext fun s ↦ not_ne_iff.mp fun hs ↦ hall ⟨s, hs⟩))
    choose sOf hsOf using hwnz
    let N : S := ∏ w : Tnz, sOf w; let wN : Tnz := ⟨⟨z N, hmz N⟩, hnz N⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sOf (Finset.mem_univ wN)
    refine (hsOf wN ?_).elim
    change QuotientAddGroup.mk (v N) = (0 : A ⧸ nsmulRange A (sOf wN : ℕ))
    rw [QuotientAddGroup.eq_zero_iff, mem_nsmulRange_iff]
    exact ⟨(c : ℕ) • u N, by
      have hNval : (N : ℕ) = (sOf wN : ℕ) * (c : ℕ) := congrArg Subtype.val hc
      dsimp only [v]; rw [hNval, mul_nsmul' (u N) (sOf wN : ℕ) (c : ℕ)]⟩

/-- If the `m`-torsion of `ModNsmulInvLimit A S` is finite for every `m ∈ S`, then
`(toModNsmulInvLimit A S).ker` is `S`-divisible. -/
theorem isSetDivisible_ker_toModNsmulInvLimit {A : Type*} [AddCommGroup A] {S : Submonoid ℕ}
    (hfin : ∀ m : S, Finite {z : ModNsmulInvLimit A S // (m : ℕ) • z = 0}) :
    IsSetDivisible (S : Set ℕ) (toModNsmulInvLimit A S).ker := by
  rw [isSetDivisible_iff]; rintro n hn _ ⟨x, hx⟩
  obtain ⟨y, hy, hyx⟩ := exists_mem_ker_toModNsmulInvLimit_nsmul_eq ⟨n, hn⟩ (hfin ⟨n, hn⟩) hx
  exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- Comparison with an inverse system `(B s)_{s ∈ S}` via compatible injections
`ι s : (A ⧸ nsmulRange A s) →+ B s`. -/
theorem isSetDivisible_ker_of_injective_invSystem {A : Type*} [AddCommGroup A] {S : Submonoid ℕ}
    {B : S → Type*} [∀ s, AddCommGroup (B s)] (π : ∀ ⦃s t : S⦄, (s : ℕ) ∣ (t : ℕ) → B t →+ B s)
    (ι : ∀ s : S, (A ⧸ nsmulRange A (s : ℕ)) →+ B s) (hι : ∀ s : S, Function.Injective (ι s))
    (hcomm : ∀ ⦃s t : S⦄ (h : (s : ℕ) ∣ (t : ℕ)),
      (π h).comp (ι t) = (ι s).comp (modNsmulTransition A h))
    (hfin : ∀ m : S, Finite {y : ∀ s : S, B s //
      (∀ ⦃s t : S⦄ (h : (s : ℕ) ∣ (t : ℕ)), π h (y t) = y s) ∧ (m : ℕ) • y = 0}) :
    IsSetDivisible (S : Set ℕ) (toModNsmulInvLimit A S).ker := by
  refine isSetDivisible_ker_toModNsmulInvLimit fun m ↦ ?_; let _ := hfin m
  refine Finite.of_injective (fun z : {z : ModNsmulInvLimit A S // (m : ℕ) • z = 0} ↦
    (⟨fun s ↦ ι s (z.val.val s), fun s t h ↦ by
        simpa only [AddMonoidHom.comp_apply, z.val.property h] using DFunLike.congr_fun (hcomm h)
            (z.val.val t),
      funext fun s ↦ by
        have hz : (m : ℕ) • z.val.val s = 0 := congrFun (congrArg Subtype.val z.property) s
        change (m : ℕ) • ι s (z.val.val s) = 0; rw [← map_nsmul, hz, map_zero]⟩ :
      {y : ∀ s : S, B s //
        (∀ ⦃s t : S⦄ (h : (s : ℕ) ∣ (t : ℕ)), π h (y t) = y s) ∧ (m : ℕ) • y = 0}))
    fun z₁ z₂ h ↦ Subtype.ext (Subtype.ext (funext fun s ↦
      hι s (congrFun (congrArg Subtype.val h) s)))

/-- Every divisible subgroup `D' ≤ A` lies in `(toModNsmulInvLimit A (Submonoid.pos ℕ)).ker`. -/
theorem le_ker_toModNsmulInvLimit_pos_of_isDivisible {A : Type*} [AddCommGroup A]
    (D' : AddSubgroup A) (hD' : IsDivisible D') :
    D' ≤ (toModNsmulInvLimit A (Submonoid.pos ℕ)).ker := by
  rw [ker_toModNsmulInvLimit]; intro x hx; rw [AddSubgroup.mem_iInf]; rintro ⟨n, hn⟩
  obtain ⟨⟨y, _⟩, hyx⟩ := (isDivisible_iff D').mp hD' ⟨x, hx⟩ n hn
  exact ⟨y, congrArg Subtype.val hyx⟩

/-- For `S = Submonoid.pos ℕ`, finiteness of `m`-torsion of `ModNsmulInvLimit A (Submonoid.pos ℕ)`
for all `m > 0` makes `(toModNsmulInvLimit A (Submonoid.pos ℕ)).ker` the greatest divisible
subgroup of `A`. -/
theorem isDivisible_and_maximal_ker_toModNsmulInvLimit_pos {A : Type*} [AddCommGroup A]
    (hfin : ∀ m : Submonoid.pos ℕ,
      Finite {z : ModNsmulInvLimit A (Submonoid.pos ℕ) // (m : ℕ) • z = 0}) :
    IsDivisible (toModNsmulInvLimit A (Submonoid.pos ℕ)).ker ∧
      ∀ D' : AddSubgroup A, IsDivisible D' →
        D' ≤ (toModNsmulInvLimit A (Submonoid.pos ℕ)).ker :=
  ⟨(isSetDivisible_pos_iff_isDivisible _).mp (isSetDivisible_ker_toModNsmulInvLimit hfin),
    le_ker_toModNsmulInvLimit_pos_of_isDivisible⟩
end AddCommGroup

namespace AddMonoidHom
/-- Kernel divisibility chase along a commutative ladder: given a commutative diagram with
`Injective i`, exact top row `K →+ M →+ N`, and injective `i' : K' →+ M'`, if `β.ker` is
`S`-divisible and `γ.ker` has trivial `n`-torsion for all positive `n ∈ S`, then `α.ker` is
`S`-divisible. -/
theorem isSetDivisible_ker_left_of_comm_exact {S : Set ℕ} {K M N K' M' N' : Type*}
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup K'] [AddCommGroup M']
    [AddCommGroup N'] {i : K →+ M} {π : M →+ N} {i' : K' →+ M'} {π' : M' →+ N'}
    {α : K →+ K'} {β : M →+ M'} {γ : N →+ N'} (hi : Function.Injective i)
    (hex : Function.Exact i π) (hi' : Function.Injective i') (hcomm₁ : β.comp i = i'.comp α)
    (hcomm₂ : π'.comp β = γ.comp π) (hγ_tor : ∀ n ∈ S, 0 < n → ∀ z : N, γ z = 0 → n • z = 0 → z = 0)
    (hker : AddCommGroup.IsSetDivisible S β.ker) : AddCommGroup.IsSetDivisible S α.ker := by
  rw [AddCommGroup.isSetDivisible_iff]; intro n hn hp ⟨k, hk⟩
  have hik : i k ∈ β.ker := by
    rw [AddMonoidHom.mem_ker] at hk ⊢; have hc := DFunLike.congr_fun hcomm₁ k
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hk, map_zero] at hc; exact hc
  obtain ⟨⟨m, hm⟩, hmk⟩ := AddCommGroup.isSetDivisible_iff.mp hker n hn hp ⟨i k, hik⟩
  have hnm : n • m = i k := congrArg Subtype.val hmk
  have hπm : γ (π m) = 0 := by
    have hc := DFunLike.congr_fun hcomm₂ m
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hm, map_zero] at hc; exact hc.symm
  obtain ⟨k₀, rfl⟩ := (hex m).mp (hγ_tor n hn hp (π m) hπm
    (by rw [← map_nsmul, hnm, (hex (i k)).mpr ⟨k, rfl⟩]))
  exact ⟨⟨k₀, hi' (by rw [map_zero]; exact (DFunLike.congr_fun hcomm₁ k₀).symm.trans hm)⟩,
    Subtype.ext (hi (by change i (n • k₀) = i k; rw [map_nsmul, hnm]))⟩

/-- Specialization of `isSetDivisible_ker_left_of_comm_exact` when `β ∘ i = 0`. -/
theorem isSetDivisible_of_comm_exact_zero {S : Set ℕ} {K M N M' N' : Type*}
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    {i : K →+ M} {π : M →+ N} {π' : M' →+ N'} {β : M →+ M'} {γ : N →+ N'}
    (hi : Function.Injective i) (hex : Function.Exact i π) (hβi : β.comp i = 0)
    (hcomm : π'.comp β = γ.comp π) (hγ_tor : ∀ n ∈ S, 0 < n → ∀ z : N, γ z = 0 → n • z = 0 → z = 0)
    (hker : AddCommGroup.IsSetDivisible S β.ker) : AddCommGroup.IsSetDivisible S K := by
  have hker_top : (0 : K →+ PUnit.{1}).ker = ⊤ :=
    AddSubgroup.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  let e : (0 : K →+ PUnit.{1}).ker ≃+ K :=
    (AddEquiv.addSubgroupCongr hker_top).trans AddSubgroup.topEquiv
  exact (isSetDivisible_ker_left_of_comm_exact hi hex (i' := (0 : PUnit.{1} →+ M'))
    (fun x y _ ↦ Subsingleton.elim x y) hβi hcomm hγ_tor hker).of_surjective
      e.toAddMonoidHom e.surjective

/-- Induced cokernel exactness along a commutative diagram: given exact rows `A₁ →+ A₂ →+ A₃` and
`0 → B₁ →+ B₂ →+ B₃` with injective `γ : A₃ →+ B₃`, the induced sequence
`0 → B₁ ⧸ α.range →+ B₂ ⧸ β.range →+ B₃ ⧸ (γ.comp π₁).range` has injective first map and is exact
in the middle. -/
theorem injective_and_exact_coker_of_right_injective {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    {i₁ : A₁ →+ A₂} {π₁ : A₂ →+ A₃} {i₂ : B₁ →+ B₂} {π₂ : B₂ →+ B₃}
    {α : A₁ →+ B₁} {β : A₂ →+ B₂} {γ : A₃ →+ B₃}
    (hex₁ : Function.Exact i₁ π₁) (hi₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ π₂)
    (hcomm₁ : β.comp i₁ = i₂.comp α) (hcomm₂ : π₂.comp β = γ.comp π₁) (hγ : Function.Injective γ) :
    let f₁ : (B₁ ⧸ α.range) →+ (B₂ ⧸ β.range) := QuotientAddGroup.map α.range β.range i₂
      fun _ ⟨a₁, ha₁⟩ ↦ ⟨i₁ a₁, (DFunLike.congr_fun hcomm₁ a₁).trans (congrArg i₂ ha₁)⟩
    let f₂ : (B₂ ⧸ β.range) →+ (B₃ ⧸ (γ.comp π₁).range) :=
      QuotientAddGroup.map β.range (γ.comp π₁).range π₂
        fun _ ⟨a₂, ha₂⟩ ↦ ⟨a₂, (DFunLike.congr_fun hcomm₂ a₂).symm.trans (congrArg π₂ ha₂)⟩
    Function.Injective f₁ ∧ Function.Exact f₁ f₂ := by
  intro f₁ f₂
  have hinj : Function.Injective f₁ := (injective_iff_map_eq_zero f₁).mpr fun q hq ↦ by
    obtain ⟨b₁, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (i₂ b₁) = (0 : B₂ ⧸ β.range) at hq
    rw [QuotientAddGroup.eq_zero_iff] at hq ⊢; obtain ⟨a₂, ha₂⟩ := hq
    have hπ₁ : π₁ a₂ = 0 := hγ <| by
      have hc := DFunLike.congr_fun hcomm₂ a₂
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ha₂, (hex₂ (i₂ b₁)).mpr ⟨b₁, rfl⟩] at hc
      exact hc.symm.trans (map_zero γ).symm
    obtain ⟨a₁, rfl⟩ := (hex₁ a₂).mp hπ₁
    exact ⟨a₁, hi₂ ((DFunLike.congr_fun hcomm₁ a₁).symm.trans ha₂)⟩
  refine ⟨hinj, fun q ↦ ?_⟩; obtain ⟨b₂, rfl⟩ := QuotientAddGroup.mk_surjective q
  change QuotientAddGroup.mk (π₂ b₂) = (0 : B₃ ⧸ (γ.comp π₁).range) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨a₂, ha₂⟩
    obtain ⟨b₁, hb₁⟩ := (hex₂ (b₂ - β a₂)).mp
      (by rw [map_sub, ← ha₂]; exact sub_eq_zero.mpr (DFunLike.congr_fun hcomm₂ a₂).symm)
    refine ⟨QuotientAddGroup.mk b₁, ?_⟩
    change QuotientAddGroup.mk (i₂ b₁) = (QuotientAddGroup.mk b₂ : B₂ ⧸ β.range)
    rw [QuotientAddGroup.eq]; exact ⟨a₂, by rw [hb₁, neg_sub, sub_add_cancel]⟩
  · rintro ⟨q₁, hq₁⟩; obtain ⟨b₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    change QuotientAddGroup.mk (i₂ b₁) = (QuotientAddGroup.mk b₂ : B₂ ⧸ β.range) at hq₁
    rw [QuotientAddGroup.eq] at hq₁; obtain ⟨a₂, ha₂⟩ := hq₁
    have hc : π₂ (β a₂) = (γ.comp π₁) a₂ := DFunLike.congr_fun hcomm₂ a₂
    refine ⟨a₂, ?_⟩
    rw [← hc, ha₂, map_add, map_neg, (hex₂ (i₂ b₁)).mpr ⟨b₁, rfl⟩, neg_zero, zero_add]

/-- Left-exact finiteness of torsion: if `0 → X → Y → Z` is left exact and `torsion X`, `torsion Z`
are finite, then `torsion Y` is finite. -/
theorem finite_torsion_of_leftExact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] {f : X →+ Y} {g : Y →+ Z} (hf : Function.Injective f)
    (hex : Function.Exact f g) (hX : Finite (AddCommGroup.torsion X))
    (hZ : Finite (AddCommGroup.torsion Z)) : Finite (AddCommGroup.torsion Y) := by
  let gTor : AddCommGroup.torsion Y →+ AddCommGroup.torsion Z :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨g y, (AddCommGroup.mem_torsion _).mpr <|
        let ⟨n, hn, hy₀⟩ :=
          isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion y).mp hy)
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hy₀, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b ↦ Subtype.ext (map_add g a.val b.val) }
  rw [gTor.finite_iff_finite_ker_range]; refine ⟨?_, Subtype.finite⟩
  have hker_le : ∀ z : gTor.ker, ∃ x : AddCommGroup.torsion X, f x.val = z.val.val := by
    rintro ⟨⟨y, hy⟩, hgy⟩; obtain ⟨x, rfl⟩ := (hex y).mp (congrArg Subtype.val hgy)
    obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp hy)
    exact ⟨⟨x, (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, hf (by rw [map_nsmul, map_zero, hny])⟩)⟩, rfl⟩
  choose φ hφ using hker_le; exact Finite.of_injective φ fun z₁ z₂ hz ↦
    Subtype.ext (Subtype.ext ((hφ z₁).symm.trans ((congrArg (fun t ↦ f t.val) hz).trans (hφ z₂))))

/-- If `f : V →+ P` has finite range and `torsion P` is finite, then `torsion (P ⧸ f.range)` is
finite. -/
theorem finite_torsion_quotient_of_finite_range {V P : Type*} [AddCommGroup V] [AddCommGroup P]
    (f : V →+ P) [Finite f.range] (hP : Finite (AddCommGroup.torsion P)) :
    Finite (AddCommGroup.torsion (P ⧸ f.range)) := by
  let qMap : AddCommGroup.torsion P →+ AddCommGroup.torsion (P ⧸ f.range) :=
    { toFun := fun x ↦ ⟨QuotientAddGroup.mk x.val, (AddCommGroup.mem_torsion _).mpr <|
        let ⟨n, hn, hp₀⟩ :=
          isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion x.val).mp x.property)
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn,
          by rw [← QuotientAddGroup.mk_nsmul, hp₀, QuotientAddGroup.mk_zero]⟩⟩
      map_zero' := Subtype.ext (QuotientAddGroup.mk_zero _)
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  refine Finite.of_surjective qMap fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨n, hn, hnp⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp hq)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hnp
  exact ⟨⟨p, (AddCommGroup.mem_torsion p).mpr <| isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨Nat.card f.range * n, Nat.mul_pos Nat.card_pos hn, by
      rw [mul_nsmul']
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨n • p, hnp⟩ : f.range)))⟩⟩, rfl⟩

/-- Divisible-kernel splitting for maps with finite range: if `f : V →+ P` has divisible kernel
`f.ker` and finite range `f.range`, then `V ≃+ f.ker × f.range`. -/
theorem divisible_prod_finite_of_finite_range {V P : Type*} [AddCommGroup V] [AddCommGroup P]
    (f : V →+ P) [hker : PaperLib.AddCommGroup.IsDivisible f.ker] [hfin : Finite f.range] :
    PaperLib.AddCommGroup.IsDivisible f.ker ∧ Finite f.range ∧ Nonempty (V ≃+ f.ker × f.range) :=
  ⟨hker, hfin, ⟨f.ker.divisibleProdQuotientEquiv.trans
    (AddEquiv.prodCongr (AddEquiv.refl f.ker) (QuotientAddGroup.quotientKerEquivRange f))⟩⟩
end AddMonoidHom
end JannsenSaitoInvLimit

/-! ### Pontryagin Duality, Prime-to-$p$ Torsion, Projection Pairing, and Four-Lemma Lift -/
section PontryaginTorsionAndPairing
/-- `AddCircle p = 𝕜 ⧸ zmultiples p` is divisible whenever `𝕜` is divisible. -/
instance AddCircle.instIsDivisible {𝕜 : Type*} [AddCommGroup 𝕜] [PaperLib.AddCommGroup.IsDivisible
  𝕜]
    (p : 𝕜) : PaperLib.AddCommGroup.IsDivisible (AddCircle p) :=
  inferInstanceAs (PaperLib.AddCommGroup.IsDivisible (𝕜 ⧸ AddSubgroup.zmultiples p))

/-- Contravariant exactness of `CharacterModule.dual`: if `A →+ B →+ C` is exact at `B`, then
`CharacterModule C →+ CharacterModule B →+ CharacterModule A` is exact at `CharacterModule B`. -/
theorem CharacterModule.dual_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hex : Function.Exact f g) :
    Function.Exact (CharacterModule.dual g.toIntLinearMap)
      (CharacterModule.dual f.toIntLinearMap) := by
  intro χ; refine ⟨fun hχ ↦ ?_, ?_⟩
  · let χ₀ : B →+ AddCircle (1 : ℚ) := χ
    have hgker : g.ker ≤ χ₀.ker := fun b hb ↦ by
      obtain ⟨a, rfl⟩ := (hex b).mp hb; exact DFunLike.congr_fun hχ a
    let χbar : g.range →+ AddCircle (1 : ℚ) :=
      (QuotientAddGroup.lift g.ker χ₀ hgker).comp
        (QuotientAddGroup.quotientKerEquivRange g).symm.toAddMonoidHom
    obtain ⟨ψ, hψ⟩ :=
      (PaperLib.AddCommGroup.IsDivisible.baer_int (AddCircle (1 :
        ℚ))).extension_property_addMonoidHom
        g.range.subtype g.range.subtype_injective χbar
    refine ⟨ψ, DFunLike.ext _ _ fun b ↦ ?_⟩
    have hsymm : (QuotientAddGroup.quotientKerEquivRange g).symm ⟨g b, b, rfl⟩ =
        QuotientAddGroup.mk b :=
      (QuotientAddGroup.quotientKerEquivRange g).injective (by rw [AddEquiv.apply_symm_apply]; rfl)
    have hb := DFunLike.congr_fun hψ ⟨g b, b, rfl⟩
    change ψ (g b) = QuotientAddGroup.lift g.ker χ₀ hgker
      ((QuotientAddGroup.quotientKerEquivRange g).symm ⟨g b, b, rfl⟩) at hb
    rw [hsymm, QuotientAddGroup.lift_mk] at hb; exact hb
  · rintro ⟨ψ, rfl⟩; refine DFunLike.ext _ _ fun a ↦ ?_
    change ψ (g (f a)) = 0; rw [(hex (f a)).mpr ⟨a, rfl⟩, map_zero]

/-- `CharacterModule A` (`Hom(A, ℚ/ℤ)`) is finite if and only if `A` is finite. -/
@[simp] theorem CharacterModule.finite_iff (A : Type*) [AddCommGroup A] :
    Finite (CharacterModule A) ↔ Finite A := by
  refine ⟨fun hfin ↦ ?_, fun _ ↦ inferInstance⟩
  let _ : Finite (CharacterModule (CharacterModule A)) := inferInstance
  exact @Finite.of_injective A (CharacterModule (CharacterModule A)) ‹_› AddMonoidHom.eval
    (TauCeti.CharacterModule.eval_injective A)

namespace AddCommGroup
/-- Discrete Pontryagin dual $\mathrm{Hom}(A, \mathbb{Q}/\mathbb{Z})$, defined transparently as
`CharacterModule A`. -/
abbrev PontryaginDual (A : Type*) [AddCommGroup A] : Type _ := CharacterModule A

/-- Contravariant pullback `(f : A →+ B) ↦ CharacterModule.dual f.toIntLinearMap` on
`PontryaginDual`. -/
def PontryaginDual.precomp {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    PontryaginDual B →+ PontryaginDual A :=
  (CharacterModule.dual f.toIntLinearMap).toAddMonoidHom

/-- Pointwise evaluation of `PontryaginDual.precomp`. -/
@[simp, grind =] theorem PontryaginDual.precomp_apply {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (f : A →+ B) (χ : PontryaginDual B) (a : A) : precomp f χ a = χ (f a) := rfl

/-- `PontryaginDual.precomp f` is surjective if and only if `f` is injective. -/
@[simp] theorem PontryaginDual.precomp_surjective_iff_injective {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (f : A →+ B) : Function.Surjective (precomp f) ↔ Function.Injective f :=
  CharacterModule.dual_surjective_iff_injective (f := f.toIntLinearMap)

/-- `PontryaginDual.precomp f` is injective if and only if `f` is surjective. -/
@[simp] theorem PontryaginDual.precomp_injective_iff_surjective {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (f : A →+ B) : Function.Injective (precomp f) ↔ Function.Surjective f :=
  CharacterModule.dual_injective_iff_surjective (f := f.toIntLinearMap)

/-- Contravariant exactness of `PontryaginDual.precomp`. -/
theorem PontryaginDual.exact_precomp {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hex : Function.Exact f g) :
    Function.Exact (precomp g) (precomp f) := CharacterModule.dual_exact hex
end AddCommGroup

/-- The prime-to-$p$ torsion subgroup $G\{p'\}$ of a commutative group `G` for any `p : ℕ`. -/
@[to_additive
  /-- The prime-to-$p$ torsion subgroup $A\{p'\}$ of an additive commutative group `A`. -/]
def CommGroup.primeToPTorsion (G : Type*) [CommGroup G] (p : ℕ) : Subgroup G where
  carrier := {g : G | IsOfFinOrder g ∧ Nat.Coprime (orderOf g) p}
  one_mem' := ⟨IsOfFinOrder.one, by rw [orderOf_one]; exact Nat.coprime_one_left p⟩
  mul_mem' {x y} hx hy := ⟨(Commute.all x y).isOfFinOrder_mul hx.1 hy.1,
    (hx.2.mul_left hy.2).coprime_dvd_left
      ((Commute.all x y).orderOf_mul_dvd_lcm.trans (Nat.lcm_dvd_mul _ _))⟩
  inv_mem' {x} hx := ⟨hx.1.inv, by rw [orderOf_inv]; exact hx.2⟩

/-- Definitional carrier of `CommGroup.primeToPTorsion`. -/
@[to_additive /-- Definitional carrier of `AddCommGroup.primeToPTorsion`. -/]
lemma CommGroup.primeToPTorsion_def (G : Type*) [CommGroup G] (p : ℕ) :
    (CommGroup.primeToPTorsion G p : Set G) =
      {g : G | IsOfFinOrder g ∧ Nat.Coprime (orderOf g) p} := rfl

/-- Membership criterion for `CommGroup.primeToPTorsion`. -/
@[to_additive (attr := simp, grind =)
  /-- Membership criterion for `AddCommGroup.primeToPTorsion`. -/]
theorem CommGroup.mem_primeToPTorsion_iff {G : Type*} [CommGroup G] {p : ℕ} {g : G} :
    g ∈ CommGroup.primeToPTorsion G p ↔ IsOfFinOrder g ∧ Nat.Coprime (orderOf g) p := Iff.rfl

/-- Characterization of `CommGroup.primeToPTorsion G p` via `∃ n > 0, Coprime n p ∧ g ^ n = 1`. -/
@[to_additive
  /-- Characterization of `AddCommGroup.primeToPTorsion` via `∃ n > 0, Coprime n p ∧ n • a = 0`. -/]
theorem CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one {G : Type*} [CommGroup G] {p : ℕ}
    {g : G} : g ∈ CommGroup.primeToPTorsion G p ↔ ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ g ^ n = 1 :=
  ⟨fun ⟨hg, hcop⟩ ↦ ⟨orderOf g, hg.orderOf_pos, hcop, pow_orderOf_eq_one g⟩,
    fun ⟨n, hn, hcop, hgn⟩ ↦ ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hgn⟩,
      hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hgn)⟩⟩

/-- At `p = 1`, `CommGroup.primeToPTorsion G 1` equals `CommGroup.torsion G`. -/
@[to_additive (attr := simp, grind =)
  /-- At `p = 1`, `AddCommGroup.primeToPTorsion A 1` equals `AddCommGroup.torsion A`. -/]
theorem CommGroup.primeToPTorsion_one (G : Type*) [CommGroup G] :
    CommGroup.primeToPTorsion G 1 = CommGroup.torsion G := by
  ext g; simp [CommGroup.mem_primeToPTorsion_iff, CommGroup.mem_torsion]

/-- Short exactness of `1 → F → torsion U → torsion X → 1` along `1 → F → U → X → 1` when `F` is
periodic (`IsMulTorsion F`). -/
@[to_additive
  /-- Short exactness of `0 → F → torsion U → torsion X → 0` when `F` is periodic. -/]
theorem MonoidHom.exact_torsion_of_shortExact {F U X : Type*} [CommGroup F] [CommGroup U]
    [CommGroup X] {f : F →* U} {g : U →* X} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.MulExact f g) (hF : IsMulTorsion F) :
    let fT : F →* CommGroup.torsion U :=
      { toFun := fun w ↦ ⟨f w, (CommGroup.mem_torsion _).mpr (f.isOfFinOrder (hF w))⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) }
    let gT : CommGroup.torsion U →* CommGroup.torsion X :=
      { toFun := fun u ↦ ⟨g u.val, (CommGroup.mem_torsion _).mpr
          (g.isOfFinOrder ((CommGroup.mem_torsion u.val).mp u.property))⟩
        map_one' := Subtype.ext (map_one g)
        map_mul' := fun a b ↦ Subtype.ext (map_mul g a.val b.val) }
    Function.Injective fT ∧ Function.Surjective gT ∧ Function.MulExact fT gT := by
  intro fT gT; refine ⟨fun a b h ↦ hf (congrArg Subtype.val h), ?_, fun ⟨u, _⟩ ↦ ?_⟩
  · rintro ⟨x, hx⟩; obtain ⟨u, rfl⟩ := hg x
    obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hx)
    rw [← map_pow] at hun; obtain ⟨w, hw⟩ := (hex (u ^ n)).mp hun
    obtain ⟨m, hm, hwm⟩ := isOfFinOrder_iff_pow_eq_one.mp (hF w)
    exact ⟨⟨u, (CommGroup.mem_torsion u).mpr <| isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n * m, Nat.mul_pos hn hm, by rw [pow_mul, ← hw, ← map_pow, hwm, map_one]⟩⟩, rfl⟩
  · rw [Subtype.ext_iff]
    exact ⟨fun hgu ↦ ((hex u).mp hgu).imp fun w hw ↦ Subtype.ext hw,
      fun ⟨w, hw⟩ ↦ (hex u).mpr ⟨w, congrArg Subtype.val hw⟩⟩

/-- Equivalence `Finite (torsion U) ↔ Finite (torsion X)` along `1 → F → U → X → 1` (`Finite F`). -/
@[to_additive
  /-- Equivalence `Finite (torsion U) ↔ Finite (torsion X)` along `0 → F → U → X → 0`. -/]
theorem MonoidHom.finite_torsion_iff_of_shortExact {F U X : Type*} [CommGroup F] [CommGroup U]
    [CommGroup X] [Finite F] {f : F →* U} {g : U →* X} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.MulExact f g) :
    Finite (CommGroup.torsion U) ↔ Finite (CommGroup.torsion X) := by
  obtain ⟨_, hgT, hexT⟩ := MonoidHom.exact_torsion_of_shortExact hf hg hex isMulTorsion_of_finite
  set fT : F →* CommGroup.torsion U :=
    { toFun := fun w ↦ ⟨f w, (CommGroup.mem_torsion _).mpr
        (f.isOfFinOrder (isMulTorsion_of_finite w))⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) }
  set gT : CommGroup.torsion U →* CommGroup.torsion X :=
    { toFun := fun u ↦ ⟨g u.val, (CommGroup.mem_torsion _).mpr
        (g.isOfFinOrder ((CommGroup.mem_torsion u.val).mp u.property))⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b ↦ Subtype.ext (map_mul g a.val b.val) }
  have hker : gT.ker = fT.range := Subgroup.ext fun u ↦ hexT u
  have hrng : gT.range = ⊤ := eq_top_iff.mpr fun x _ ↦ hgT x
  have hfT : Finite fT.range := Finite.of_surjective fT.rangeRestrict fT.rangeRestrict_surjective
  rw [gT.finite_iff_finite_ker_range, hker, hrng, Subgroup.topEquiv.finite_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfT, h⟩⟩

/-- Short exactness of prime-to-`p` torsion `1 → F → U{p'} → X{p'} → 1` along `1 → F → U → X → 1`
when every element of `F` has finite order coprime to `p`. -/
@[to_additive
  /-- Short exactness of `0 → F → U{p'} → X{p'} → 0` when `F` has prime-to-$p$ finite orders. -/]
theorem MonoidHom.exact_primeToPTorsion_of_shortExact {F U X : Type*} [CommGroup F] [CommGroup U]
    [CommGroup X] {p : ℕ} {f : F →* U} {g : U →* X} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.MulExact f g)
    (hF : ∀ w : F, IsOfFinOrder w ∧ Nat.Coprime (orderOf w) p) :
    let fP : F →* CommGroup.primeToPTorsion U p :=
      { toFun := fun w ↦ ⟨f w, CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mpr
          ⟨orderOf w, (hF w).1.orderOf_pos, (hF w).2,
            by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) }
    let gP : CommGroup.primeToPTorsion U p →* CommGroup.primeToPTorsion X p :=
      { toFun := fun u ↦ ⟨g u.val,
          let ⟨n, hn, hc, hun⟩ := CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mp u.property
          CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mpr
            ⟨n, hn, hc, by rw [← map_pow, hun, map_one]⟩⟩
        map_one' := Subtype.ext (map_one g)
        map_mul' := fun a b ↦ Subtype.ext (map_mul g a.val b.val) }
    Function.Injective fP ∧ Function.Surjective gP ∧ Function.MulExact fP gP := by
  intro fP gP; refine ⟨fun a b h ↦ hf (congrArg Subtype.val h), ?_, fun ⟨u, _⟩ ↦ ?_⟩
  · rintro ⟨x, hx⟩; obtain ⟨u, rfl⟩ := hg x
    obtain ⟨n, hn, hcop, hun⟩ := CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mp hx
    rw [← map_pow] at hun; obtain ⟨w, hw⟩ := (hex (u ^ n)).mp hun
    exact ⟨⟨u, CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mpr
      ⟨n * orderOf w, Nat.mul_pos hn (hF w).1.orderOf_pos, hcop.mul_left (hF w).2,
        by rw [pow_mul, ← hw, ← map_pow, pow_orderOf_eq_one, map_one]⟩⟩, rfl⟩
  · rw [Subtype.ext_iff]
    exact ⟨fun hgu ↦ ((hex u).mp hgu).imp fun w hw ↦ Subtype.ext hw,
      fun ⟨w, hw⟩ ↦ (hex u).mpr ⟨w, congrArg Subtype.val hw⟩⟩

/-- Equivalence `Finite (U{p'}) ↔ Finite (X{p'})` along `1 → F → U → X → 1` (`gcd(|F|, p) = 1`). -/
@[to_additive
  /-- Equivalence `Finite (U{p'}) ↔ Finite (X{p'})` along `0 → F → U → X → 0`. -/]
theorem MonoidHom.finite_primeToPTorsion_iff_of_shortExact {F U X : Type*} [CommGroup F]
    [CommGroup U] [CommGroup X] [Finite F] {p : ℕ} {f : F →* U} {g : U →* X}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.MulExact f g)
    (hcopF : Nat.Coprime (Nat.card F) p) :
    Finite (CommGroup.primeToPTorsion U p) ↔ Finite (CommGroup.primeToPTorsion X p) := by
  have hF : ∀ w : F, IsOfFinOrder w ∧ Nat.Coprime (orderOf w) p := fun w ↦
    ⟨isMulTorsion_of_finite w, hcopF.coprime_dvd_left (orderOf_dvd_natCard w)⟩
  obtain ⟨_, hgP, hexP⟩ := MonoidHom.exact_primeToPTorsion_of_shortExact hf hg hex hF
  set fP : F →* CommGroup.primeToPTorsion U p :=
    { toFun := fun w ↦ ⟨f w, CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mpr
        ⟨orderOf w, (hF w).1.orderOf_pos, (hF w).2,
          by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) }
  set gP : CommGroup.primeToPTorsion U p →* CommGroup.primeToPTorsion X p :=
    { toFun := fun u ↦ ⟨g u.val,
        let ⟨n, hn, hc, hun⟩ := CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mp u.property
        CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mpr
          ⟨n, hn, hc, by rw [← map_pow, hun, map_one]⟩⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b ↦ Subtype.ext (map_mul g a.val b.val) }
  have hker : gP.ker = fP.range := Subgroup.ext fun u ↦ hexP u
  have hrng : gP.range = ⊤ := eq_top_iff.mpr fun x _ ↦ hgP x
  have hfP : Finite fP.range := Finite.of_surjective fP.rangeRestrict fP.rangeRestrict_surjective
  rw [gP.finite_iff_finite_ker_range, hker, hrng, Subgroup.topEquiv.finite_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfP, h⟩⟩

/-- Canonical additive decomposition `torsion A ≃+ primaryComponent A p × primeToPTorsion A p` for
`p = 1 ∨ p.Prime`. -/
noncomputable def AddCommGroup.torsionEquivPrimaryProdPrimeToP (A : Type*) [AddCommGroup A]
    {p : ℕ} (hp : p = 1 ∨ p.Prime) : AddCommGroup.torsion A ≃+
      AddCommGroup.primaryComponent A p × AddCommGroup.primeToPTorsion A p := by
  have hp_pos : 0 < p := by rcases hp with rfl | hp'; exacts [Nat.one_pos, hp'.pos]
  let sumHom : AddCommGroup.primaryComponent A p × AddCommGroup.primeToPTorsion A p →+
      AddCommGroup.torsion A :=
    { toFun := fun q ↦ ⟨q.1.val + q.2.val, (AddCommGroup.torsion A).add_mem
        (let ⟨k, hk⟩ := q.1.property; (AddCommGroup.mem_torsion _).mpr
          (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp_pos k, hk⟩))
        ((AddCommGroup.mem_torsion _).mpr q.2.property.1)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun x y ↦ Subtype.ext (add_add_add_comm x.1.val x.2.val y.1.val y.2.val).symm }
  refine (AddEquiv.ofBijective sumHom ⟨?_, ?_⟩).symm
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have hsub : (a₁ - a₂) + (b₁ - b₂) = 0 :=
      (sub_add_sub_comm a₁ a₂ b₁ b₂).trans (sub_eq_zero.mpr (congrArg Subtype.val heq))
    have ha_mem := (AddCommGroup.primaryComponent A p).sub_mem ha₁ ha₂
    have hb_mem := (AddCommGroup.primeToPTorsion A p).sub_mem hb₁ hb₂
    have ha0 : a₁ - a₂ = 0 := by
      rcases hp with rfl | hp'
      · rcases ha_mem with ⟨k, hk⟩; simpa [one_pow, one_smul] using hk
      · rcases ha_mem with ⟨k, hk⟩
        obtain ⟨m, _, hcop, hmb⟩ :=
          AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero.mp hb_mem
        have hma : m • (a₁ - a₂) = 0 := by
          rw [eq_neg_of_add_eq_zero_left hsub, smul_neg, hmb, neg_zero]
        exact AddSubgroup.mem_bot.mp
          (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hk hma (hcop.symm.pow_left k))
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha0))
      (Subtype.ext (sub_eq_zero.mp (by simpa [ha0] using hsub)))
  · rintro ⟨x, hx⟩; rcases hp with rfl | hp'
    · exact ⟨(0, ⟨x, by simpa using hx⟩), Subtype.ext (zero_add x)⟩
    · have hpos : 0 < addOrderOf x := ((AddCommGroup.mem_torsion x).mp hx).addOrderOf_pos
      obtain ⟨k, m, hnd, hord⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' p hp'.ne_one
      have hcop : Nat.Coprime (p ^ k) m := (hp'.coprime_iff_not_dvd.mpr hnd).pow_left k
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hpos.ne' (by rw [hord, hm0, mul_zero])
      let x₁ := AddGroup.coprimeSummandFst x (p ^ k) m
      let x₂ := AddGroup.coprimeSummandSnd x (p ^ k) m
      have hx₁ : p ^ k • x₁ = 0 := by
        have h1 := addOrderOf_nsmul_eq_zero x₁
        rwa [AddGroup.addOrderOf_coprimeSummandFst hord hcop] at h1
      have hx₂ : m • x₂ = 0 := by
        have h2 := addOrderOf_nsmul_eq_zero x₂
        rwa [AddGroup.addOrderOf_coprimeSummandSnd hord hcop] at h2
      exact ⟨(⟨x₁, k, hx₁⟩, ⟨x₂, AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero.mpr
        ⟨m, hm_pos, (hp'.coprime_iff_not_dvd.mpr hnd).symm, hx₂⟩⟩),
        Subtype.ext (AddGroup.coprimeSummandFst_add_coprimeSummandSnd x hcop)⟩

/-- Canonical multiplicative decomposition
`torsion G ≃* primaryComponent G p × primeToPTorsion G p` for `p = 1 ∨ p.Prime`. -/
noncomputable def CommGroup.torsionEquivPrimaryProdPrimeToP (G : Type*) [CommGroup G]
    {p : ℕ} (hp : p = 1 ∨ p.Prime) : CommGroup.torsion G ≃*
      (AddCommGroup.primaryComponent (Additive G) p).toSubgroup' ×
        CommGroup.primeToPTorsion G p := by
  have hp_pos : 0 < p := by rcases hp with rfl | hp'; exacts [Nat.one_pos, hp'.pos]
  let mulHom : (AddCommGroup.primaryComponent (Additive G) p).toSubgroup' ×
      CommGroup.primeToPTorsion G p →* CommGroup.torsion G :=
    { toFun := fun q ↦ ⟨q.1.val * q.2.val, (CommGroup.torsion G).mul_mem
        (let ⟨k, hk⟩ := q.1.property; (CommGroup.mem_torsion _).mpr
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp_pos k,
            Additive.ofMul.injective (by rw [ofMul_pow, ofMul_one]; exact hk)⟩))
        ((CommGroup.mem_torsion _).mpr q.2.property.1)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun x y ↦ Subtype.ext (mul_mul_mul_comm x.1.val x.2.val y.1.val y.2.val).symm }
  refine (MulEquiv.ofBijective mulHom ⟨?_, ?_⟩).symm
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have hm1 : ∀ {g : G}, g ∈ CommGroup.primeToPTorsion G p →
        Additive.ofMul g ∈ AddCommGroup.primeToPTorsion (Additive G) p := fun hg ↦
      let ⟨n, hn, hc, hgn⟩ := CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mp hg
      AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero.mpr
        ⟨n, hn, hc, by rw [← ofMul_pow, hgn, ofMul_one]⟩
    have hinj : ((⟨Additive.ofMul a₁, ha₁⟩, ⟨Additive.ofMul b₁, hm1 hb₁⟩) :
        AddCommGroup.primaryComponent (Additive G) p ×
          AddCommGroup.primeToPTorsion (Additive G) p) =
        (⟨Additive.ofMul a₂, ha₂⟩, ⟨Additive.ofMul b₂, hm1 hb₂⟩) :=
      (AddCommGroup.torsionEquivPrimaryProdPrimeToP (Additive G) hp).symm.injective
        (Subtype.ext (congrArg Additive.ofMul (congrArg Subtype.val heq)))
    exact Prod.ext
      (Subtype.ext (Additive.ofMul.injective (congrArg Subtype.val (congrArg Prod.fst hinj))))
      (Subtype.ext (Additive.ofMul.injective (congrArg Subtype.val (congrArg Prod.snd hinj))))
  · rintro ⟨x, hx⟩
    let y := (AddCommGroup.torsionEquivPrimaryProdPrimeToP (Additive G) hp)
      ⟨Additive.ofMul x, (AddCommGroup.mem_torsion _).mpr
        (isOfFinAddOrder_ofMul_iff.mpr ((CommGroup.mem_torsion x).mp hx))⟩
    have hy : y.1.val + y.2.val = Additive.ofMul x := congrArg Subtype.val
      ((AddCommGroup.torsionEquivPrimaryProdPrimeToP (Additive G) hp).symm_apply_apply _)
    obtain ⟨n, hn, hc, hny⟩ :=
        AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero.mp y.2.property
    exact ⟨(⟨Additive.toMul y.1.val, y.1.property⟩, ⟨Additive.toMul y.2.val,
      CommGroup.mem_primeToPTorsion_iff_exists_pow_eq_one.mpr
        ⟨n, hn, hc, by rw [← toMul_nsmul, hny, toMul_zero]⟩⟩),
      Subtype.ext (congrArg Additive.toMul hy)⟩

/-- For `p = 1 ∨ p.Prime`, `torsion A` is finite iff `primaryComponent A p` and
`primeToPTorsion A p` are both finite. -/
theorem AddCommGroup.finite_torsion_iff_finite_primaryComponent_and_primeToPTorsion
    (A : Type*) [AddCommGroup A] {p : ℕ} (hp : p = 1 ∨ p.Prime) :
    Finite (AddCommGroup.torsion A) ↔
      Finite (AddCommGroup.primaryComponent A p) ∧ Finite (AddCommGroup.primeToPTorsion A p) := by
  rw [(AddCommGroup.torsionEquivPrimaryProdPrimeToP A hp).toEquiv.finite_iff]
  exact ⟨fun h ↦ ⟨@Finite.of_injective _ _ h (fun a ↦ (a, 0)) fun _ _ h' ↦ (Prod.mk.inj h').1,
    @Finite.of_injective _ _ h (fun b ↦ (0, b)) fun _ _ h' ↦ (Prod.mk.inj h').2⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Multiplicative counterpart of
`AddCommGroup.finite_torsion_iff_finite_primaryComponent_and_primeToPTorsion`. -/
theorem CommGroup.finite_torsion_iff_finite_primaryComponent_and_primeToPTorsion
    (G : Type*) [CommGroup G] {p : ℕ} (hp : p = 1 ∨ p.Prime) :
    Finite (CommGroup.torsion G) ↔
      Finite (AddCommGroup.primaryComponent (Additive G) p).toSubgroup' ∧
        Finite (CommGroup.primeToPTorsion G p) := by
  rw [(CommGroup.torsionEquivPrimaryProdPrimeToP G hp).toEquiv.finite_iff]
  exact ⟨fun h ↦ ⟨@Finite.of_injective _ _ h (fun a ↦ (a, 1)) fun _ _ h' ↦ (Prod.mk.inj h').1,
    @Finite.of_injective _ _ h (fun b ↦ (1, b)) fun _ _ h' ↦ (Prod.mk.inj h').2⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Finite pigeonhole bijectivity: if `M` is finite, `f : H → M` is surjective, and some
`g : H → M` is injective, then `H` is finite, `Nat.card H = Nat.card M`, and `f` is bijective. -/
theorem Function.bijective_of_surjective_of_exists_injective {H M : Type*} [Finite M]
    {f g : H → M} (hf : Function.Surjective f) (hg : Function.Injective g) :
    Finite H ∧ Nat.card H = Nat.card M ∧ Function.Bijective f := by
  have hH : Finite H := Finite.of_injective g hg
  let _ : Fintype H := Fintype.ofFinite H; let _ : Fintype M := Fintype.ofFinite M
  have hcard : Fintype.card H = Fintype.card M :=
    le_antisymm (Fintype.card_le_of_injective g hg) (Fintype.card_le_of_surjective f hf)
  refine ⟨hH, ?_, (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]

namespace AddCommGroup
/-- Canonical isomorphism `(X →+ ZMod n) ≃+ CharacterModule X` via `ZMod.toRatAddCircle n` when
`[NeZero n]` annihilates `X`. -/
noncomputable def homZModEquivCharacterModule (X : Type*) [AddCommGroup X] (n : ℕ) [NeZero n]
    (hkill : ∀ x : X, n • x = 0) : (X →+ ZMod n) ≃+ CharacterModule X :=
  have hmem : ∀ (χ : CharacterModule X) (x : X), n • χ x = 0 := fun χ x ↦ by
    rw [← map_nsmul, hkill x, map_zero]
  let liftVal : CharacterModule X → X → ZMod n := fun χ x ↦
    (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n (hmem χ x)).choose
  have hspec : ∀ (χ : CharacterModule X) (x : X), ZMod.toRatAddCircle n (liftVal χ x) = χ x :=
    fun χ x ↦ (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n (hmem χ x)).choose_spec
  { toFun := fun φ ↦ (ZMod.toRatAddCircle n).comp φ
    invFun := fun χ ↦
      { toFun := liftVal χ
        map_zero' := ZMod.toRatAddCircle_injective n <| by rw [hspec, map_zero, map_zero]
        map_add' := fun x y ↦ ZMod.toRatAddCircle_injective n <| by
          rw [map_add, hspec, hspec, hspec, map_add] }
    left_inv := fun φ ↦ by ext x; exact ZMod.toRatAddCircle_injective n (hspec _ x)
    right_inv := fun χ ↦ DFunLike.ext _ _ fun x ↦ hspec χ x
    map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ map_add (ZMod.toRatAddCircle n) _ _ }

/-- For `[NeZero n]` and `n • X = 0`, `Nat.card (X →+ ZMod n) = Nat.card X`. -/
theorem natCard_hom_zmod (X : Type*) [AddCommGroup X] (n : ℕ) [NeZero n]
    (hkill : ∀ x : X, n • x = 0) : Nat.card (X →+ ZMod n) = Nat.card X :=
  (Nat.card_congr (homZModEquivCharacterModule X n hkill).toEquiv).trans
    (TauCeti.natCard_characterModule X)

/-- A doubly nondegenerate `CharacterModule`-valued (`AddCircle (1 : ℚ)`) pairing on finite abelian
groups `A` and `B` is perfect on both sides and satisfies `Nat.card A = Nat.card B`. -/
theorem bijective_of_injective_pairing_characterModule {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] [Finite A] [Finite B] (E : A →+ B →+ AddCircle (1 : ℚ))
    (hL : Function.Injective E) (hR : Function.Injective E.flip) :
    Function.Bijective E ∧ Function.Bijective E.flip ∧ Nat.card A = Nat.card B := by
  have _ : Finite (B →+ AddCircle (1 : ℚ)) := (CharacterModule.finite_iff B).mpr ‹Finite B›
  have _ : Finite (A →+ AddCircle (1 : ℚ)) := (CharacterModule.finite_iff A).mpr ‹Finite A›
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype (B →+ AddCircle (1 : ℚ)) := Fintype.ofFinite _
  let _ : Fintype (A →+ AddCircle (1 : ℚ)) := Fintype.ofFinite _
  have hcB : Fintype.card (B →+ AddCircle (1 : ℚ)) = Fintype.card B := by
    have h : Nat.card (B →+ AddCircle (1 : ℚ)) = Nat.card B := TauCeti.natCard_characterModule B
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  have hcA : Fintype.card (A →+ AddCircle (1 : ℚ)) = Fintype.card A := by
    have h : Nat.card (A →+ AddCircle (1 : ℚ)) = Nat.card A := TauCeti.natCard_characterModule A
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  have heq : Fintype.card A = Fintype.card B :=
    le_antisymm (hcB ▸ Fintype.card_le_of_injective E hL)
      (hcA ▸ Fintype.card_le_of_injective E.flip hR)
  refine ⟨(Fintype.bijective_iff_injective_and_card E).mpr ⟨hL, heq.trans hcB.symm⟩,
    (Fintype.bijective_iff_injective_and_card E.flip).mpr ⟨hR, heq.symm.trans hcA.symm⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, heq]

/-- A doubly nondegenerate `ZMod n`-valued pairing on finite `n`-torsion abelian groups `A` and `B`
(`[NeZero n]`) is perfect on both sides and satisfies `Nat.card A = Nat.card B`. -/
theorem bijective_of_injective_pairing_zmod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] {n : ℕ} [NeZero n] (hA : ∀ a : A, n • a = 0) (hB : ∀ b : B, n • b = 0)
    (E : A →+ B →+ ZMod n) (hL : Function.Injective E) (hR : Function.Injective E.flip) :
    Function.Bijective E ∧ Function.Bijective E.flip ∧ Nat.card A = Nat.card B := by
  let eB : (B →+ ZMod n) ≃+ (B →+ AddCircle (1 : ℚ)) := homZModEquivCharacterModule B n hB
  let eA : (A →+ ZMod n) ≃+ (A →+ AddCircle (1 : ℚ)) := homZModEquivCharacterModule A n hA
  let E' : A →+ B →+ AddCircle (1 : ℚ) := eB.toAddMonoidHom.comp E
  have hflip : E'.flip = eA.toAddMonoidHom.comp E.flip := by ext b a; rfl
  obtain ⟨hbL, hbR, hcard⟩ := bijective_of_injective_pairing_characterModule E'
    (eB.injective.comp hL) (hflip ▸ eA.injective.comp hR)
  have hbL0 : Function.Bijective (eB ∘ E) := hbL
  have hbR0 : Function.Bijective (eA ∘ E.flip) := by rw [hflip] at hbR; exact hbR
  exact ⟨(Function.Bijective.of_comp_iff' eB.bijective E).mp hbL0,
    (Function.Bijective.of_comp_iff' eA.bijective E.flip).mp hbR0, hcard⟩

/-- Projection-formula transfer of `AddCircle (1 : ℚ)`-valued perfect pairings on finite
`n`-torsion abelian groups along maps satisfying `gA (fA x) = d • x` and `gB (fB y) = d • y`
with `Nat.Coprime d n`. -/
theorem bijective_pairing_of_projection_formula_characterModule {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup A₂] [AddCommGroup B₂]
    [Finite A₂] [Finite B₂] {d n : ℕ} (hcop : Nat.Coprime d n)
    (hA₂ : ∀ x : A₂, n • x = 0) (hB₂ : ∀ y : B₂, n • y = 0)
    {fA : A₂ →+ A₁} {gA : A₁ →+ A₂} {fB : B₂ →+ B₁} {gB : B₁ →+ B₂}
    (hdA : ∀ x : A₂, gA (fA x) = d • x) (hdB : ∀ y : B₂, gB (fB y) = d • y)
    (E₁ : A₁ →+ B₁ →+ AddCircle (1 : ℚ)) (E₂ : A₂ →+ B₂ →+ AddCircle (1 : ℚ))
    (hprojL : ∀ (x : A₂) (w : B₁), E₂ x (gB w) = E₁ (fA x) w)
    (hprojR : ∀ (v : A₁) (y : B₂), E₂ (gA v) y = E₁ v (fB y))
    (hE₁L : Function.Injective E₁) (hE₁R : Function.Injective E₁.flip) :
    Function.Bijective E₂ ∧ Function.Bijective E₂.flip ∧ Nat.card A₂ = Nat.card B₂ := by
  have hinjL : Function.Injective E₂ := (injective_iff_map_eq_zero E₂).mpr fun x hx ↦ by
    have hfx : fA x = 0 := (injective_iff_map_eq_zero E₁).mp hE₁L (fA x)
      (by ext w; rw [← hprojL x w, hx]; rfl)
    have hdx : d • x = 0 := by rw [← hdA x, hfx, map_zero]
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hdx (hA₂ x) hcop)
  have hinjR : Function.Injective E₂.flip := (injective_iff_map_eq_zero E₂.flip).mpr fun y hy ↦ by
    have hfy : fB y = 0 := (injective_iff_map_eq_zero E₁.flip).mp hE₁R (fB y)
      (by ext v; change E₁ v (fB y) = 0; rw [← hprojR v y]; exact DFunLike.congr_fun hy (gA v))
    have hdy : d • y = 0 := by rw [← hdB y, hfy, map_zero]
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hdy (hB₂ y) hcop)
  exact bijective_of_injective_pairing_characterModule E₂ hinjL hinjR

/-- Projection-formula transfer of `ZMod n`-valued perfect pairings on finite `n`-torsion abelian
groups (`[NeZero n]`) along maps satisfying `gA (fA x) = d • x` and `gB (fB y) = d • y` with
`Nat.Coprime d n`. -/
theorem bijective_pairing_of_projection_formula_zmod {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup A₂] [AddCommGroup B₂]
    [Finite A₂] [Finite B₂] {d n : ℕ} [NeZero n] (hcop : Nat.Coprime d n)
    (hA₂ : ∀ x : A₂, n • x = 0) (hB₂ : ∀ y : B₂, n • y = 0)
    {fA : A₂ →+ A₁} {gA : A₁ →+ A₂} {fB : B₂ →+ B₁} {gB : B₁ →+ B₂}
    (hdA : ∀ x : A₂, gA (fA x) = d • x) (hdB : ∀ y : B₂, gB (fB y) = d • y)
    (E₁ : A₁ →+ B₁ →+ ZMod n) (E₂ : A₂ →+ B₂ →+ ZMod n)
    (hprojL : ∀ (x : A₂) (w : B₁), E₂ x (gB w) = E₁ (fA x) w)
    (hprojR : ∀ (v : A₁) (y : B₂), E₂ (gA v) y = E₁ v (fB y))
    (hE₁L : Function.Injective E₁) (hE₁R : Function.Injective E₁.flip) :
    Function.Bijective E₂ ∧ Function.Bijective E₂.flip ∧ Nat.card A₂ = Nat.card B₂ := by
  have hinjL : Function.Injective E₂ := (injective_iff_map_eq_zero E₂).mpr fun x hx ↦ by
    have hfx : fA x = 0 := (injective_iff_map_eq_zero E₁).mp hE₁L (fA x)
      (by ext w; rw [← hprojL x w, hx]; rfl)
    have hdx : d • x = 0 := by rw [← hdA x, hfx, map_zero]
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hdx (hA₂ x) hcop)
  have hinjR : Function.Injective E₂.flip := (injective_iff_map_eq_zero E₂.flip).mpr fun y hy ↦ by
    have hfy : fB y = 0 := (injective_iff_map_eq_zero E₁.flip).mp hE₁R (fB y)
      (by ext v; change E₁ v (fB y) = 0; rw [← hprojR v y]; exact DFunLike.congr_fun hy (gA v))
    have hdy : d • y = 0 := by rw [← hdB y, hfy, map_zero]
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hdy (hB₂ y) hcop)
  exact bijective_of_injective_pairing_zmod hA₂ hB₂ E₂ hinjL hinjR
end AddCommGroup

/-- Four-lemma cokernel lift and injectivity: given `X₁ →+ X₂ →+ C → 0` and `Y₁ →+ Y₂ →+ D`
exact with `d₂ ∘ ψ₁ = ψ₂ ∘ d₁`, `ψ₁` surjective, and `ψ₂` injective, there is a unique injective
homomorphism `ψbar : C →+ D` satisfying `ψbar.comp p = q.comp ψ₂`. -/
theorem AddMonoidHom.existsUnique_cokerLift_and_injective {X₁ X₂ C Y₁ Y₂ D : Type*}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup C]
    [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup D]
    {d₁ : X₁ →+ X₂} {p : X₂ →+ C} {d₂ : Y₁ →+ Y₂} {q : Y₂ →+ D}
    {ψ₁ : X₁ →+ Y₁} {ψ₂ : X₂ →+ Y₂}
    (hp : Function.Surjective p) (hex₁ : Function.Exact d₁ p) (hex₂ : Function.Exact d₂ q)
    (hcomm : d₂.comp ψ₁ = ψ₂.comp d₁) (hψ₁ : Function.Surjective ψ₁)
    (hψ₂ : Function.Injective ψ₂) :
    ∃! ψbar : C →+ D, ψbar.comp p = q.comp ψ₂ ∧ Function.Injective ψbar := by
  have hker : p.ker ≤ (q.comp ψ₂).ker := fun x₂ hx₂ ↦ by
    obtain ⟨x₁, rfl⟩ := (hex₁ x₂).mp hx₂
    have hc : d₂ (ψ₁ x₁) = ψ₂ (d₁ x₁) := DFunLike.congr_fun hcomm x₁
    change q (ψ₂ (d₁ x₁)) = 0; rw [← hc]; exact (hex₂ (d₂ (ψ₁ x₁))).mpr ⟨ψ₁ x₁, rfl⟩
  let e : X₂ ⧸ p.ker ≃+ C := QuotientAddGroup.quotientKerEquivOfSurjective p hp
  let ψbar : C →+ D := (QuotientAddGroup.lift p.ker (q.comp ψ₂) hker).comp e.symm.toAddMonoidHom
  have hcomp : ψbar.comp p = q.comp ψ₂ := by
    ext x₂
    have he : e.symm (p x₂) = QuotientAddGroup.mk x₂ :=
      e.injective ((e.apply_symm_apply (p x₂)).trans (QuotientAddGroup.kerLift_mk p x₂).symm)
    change QuotientAddGroup.lift p.ker (q.comp ψ₂) hker (e.symm (p x₂)) = q (ψ₂ x₂)
    rw [he, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply]
  have hinj : Function.Injective ψbar := (injective_iff_map_eq_zero ψbar).mpr fun c hc ↦ by
    obtain ⟨x₂, rfl⟩ := hp c
    obtain ⟨y₁, hy₁⟩ := (hex₂ (ψ₂ x₂)).mp ((DFunLike.congr_fun hcomp x₂).symm.trans hc)
    obtain ⟨x₁, rfl⟩ := hψ₁ y₁
    rw [hψ₂ ((DFunLike.congr_fun hcomm x₁).symm.trans hy₁).symm, (hex₁ (d₁ x₁)).mpr ⟨x₁, rfl⟩]
  refine ⟨ψbar, ⟨hcomp, hinj⟩, fun φ ⟨hφ, _⟩ ↦ ?_⟩
  ext c; obtain ⟨x₂, rfl⟩ := hp c
  exact (DFunLike.congr_fun hφ x₂).trans (DFunLike.congr_fun hcomp x₂).symm

/-- Four-lemma injectivity criterion for a commuting square: if `ρ : C →+ E` and injective
`θ : D →+ E` satisfy `ρ.comp p = θ.comp (q.comp ψ₂)` under the hypotheses of
`AddMonoidHom.existsUnique_cokerLift_and_injective`, then `ρ` is injective. -/
theorem AddMonoidHom.injective_of_rightExact_comm_square {X₁ X₂ C Y₁ Y₂ D E : Type*}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup C]
    [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup D] [AddCommGroup E]
    {d₁ : X₁ →+ X₂} {p : X₂ →+ C} {d₂ : Y₁ →+ Y₂} {q : Y₂ →+ D}
    {ψ₁ : X₁ →+ Y₁} {ψ₂ : X₂ →+ Y₂} {ρ : C →+ E} {θ : D →+ E}
    (hp : Function.Surjective p) (hex₁ : Function.Exact d₁ p) (hex₂ : Function.Exact d₂ q)
    (hcomm : d₂.comp ψ₁ = ψ₂.comp d₁) (hψ₁ : Function.Surjective ψ₁)
    (hψ₂ : Function.Injective ψ₂) (hθ : Function.Injective θ)
    (hsq : ρ.comp p = θ.comp (q.comp ψ₂)) : Function.Injective ρ := by
  obtain ⟨ψbar, ⟨hcomp, hinj⟩, _⟩ :=
    AddMonoidHom.existsUnique_cokerLift_and_injective hp hex₁ hex₂ hcomm hψ₁ hψ₂
  have hρ : ρ = θ.comp ψbar := by
    ext c; obtain ⟨x₂, rfl⟩ := hp c
    exact (DFunLike.congr_fun hsq x₂).trans (congrArg θ (DFunLike.congr_fun hcomp x₂).symm)
  rw [hρ]; exact hθ.comp hinj

/-! ### Nontriviality and Sharpness Witnesses -/
/-- Positive `[Nontrivial]` witness for `{2}`-divisibility on `ZMod 3`. -/
theorem AddCommGroup.exists_nontrivial_isSetDivisible_two :
    ∃ (A : Type) (_ : AddCommGroup A), Nontrivial A ∧ AddCommGroup.IsSetDivisible {2} A := by
  refine ⟨ZMod 3, inferInstance, inferInstance, ?_⟩
  rw [AddCommGroup.isSetDivisible_iff]; rintro n rfl _ x
  exact ⟨2 • x, by rw [← mul_nsmul, nsmul_eq_mul, show ((4 : ℕ) : ZMod 3) = 1 from rfl, one_mul]⟩

/-- Negative `[Nontrivial]` witness showing `{2}`-divisibility fails on `ZMod 2`. -/
theorem AddCommGroup.exists_nontrivial_not_isSetDivisible_two :
    ∃ (A : Type) (_ : AddCommGroup A), Nontrivial A ∧ ¬ AddCommGroup.IsSetDivisible {2} A := by
  refine ⟨ZMod 2, inferInstance, inferInstance, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := (AddCommGroup.isSetDivisible_iff.mp h) 2 rfl Nat.two_pos (1 : ZMod 2)
  have h0 : (2 : ℕ) • y = 0 := by
    rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  exact one_ne_zero (hy.symm.trans h0)

/-- Sharpness counterexample on `AddCircle (1 : ℚ)`: `⊥` is divisible and `AddCircle (1 : ℚ) ⧸ ⊥`
is torsion, yet `⊥` is not the greatest divisible subgroup of `AddCircle (1 : ℚ)`. -/
theorem AddCircle.not_maximal_divisible_bot_rat :
    PaperLib.AddCommGroup.IsDivisible (⊥ : AddSubgroup (AddCircle (1 : ℚ))) ∧
      IsAddTorsion (AddCircle (1 : ℚ) ⧸ (⊥ : AddSubgroup (AddCircle (1 : ℚ)))) ∧
      PaperLib.AddCommGroup.IsDivisible (⊤ : AddSubgroup (AddCircle (1 : ℚ))) ∧
      ¬ ((⊤ : AddSubgroup (AddCircle (1 : ℚ))) ≤ ⊥) := by
  have htor : IsAddTorsion (AddCircle (1 : ℚ) ⧸ (⊥ : AddSubgroup (AddCircle (1 : ℚ)))) := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (AddCircle.isAddTorsion_rat x)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, by rw [← QuotientAddGroup.mk_nsmul, hnx, QuotientAddGroup.mk_zero]⟩
  refine ⟨⟨fun x _ _ ↦ ⟨0, Subsingleton.elim _ x⟩⟩, htor,
    (PaperLib.AddCommGroup.isDivisible_congr AddSubgroup.topEquiv.symm).mp inferInstance, fun hle
      ↦ ?_⟩
  have hne : (((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ≠ 0 := fun h0 ↦ by
    have hord := AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := 2) Nat.two_pos
    rw [Nat.cast_ofNat, h0, addOrderOf_zero] at hord; omega
  exact hne (AddSubgroup.mem_bot.mp (hle trivial))

/-- Positive bounded-exponent witness on `ℚ × ZMod 6`: `(inl ℚ (ZMod 6)).range` is divisible, its
quotient is annihilated by `6 > 0`, and it is the unique greatest divisible subgroup. -/
theorem AddSubgroup.isDivisible_and_maximal_inl_range_rat_zmod :
    let D : AddSubgroup (ℚ × ZMod 6) := (AddMonoidHom.inl ℚ (ZMod 6)).range
    PaperLib.AddCommGroup.IsDivisible D ∧ (∀ q : (ℚ × ZMod 6) ⧸ D, 6 • q = 0) ∧
      ∀ D' : AddSubgroup (ℚ × ZMod 6), PaperLib.AddCommGroup.IsDivisible D' → D' ≤ D := by
  intro D
  have hD : PaperLib.AddCommGroup.IsDivisible D :=
    (AddCommGroup.isSetDivisible_univ_iff_isDivisible D).mp <|
    (AddCommGroup.IsDivisible.isSetDivisible Set.univ ℚ).of_surjective
      (AddMonoidHom.inl ℚ (ZMod 6)).rangeRestrict fun ⟨_, q, rfl⟩ ↦ ⟨q, rfl⟩
  have hkill : ∀ q : (ℚ × ZMod 6) ⧸ D, 6 • q = 0 := fun q ↦ by
    obtain ⟨⟨r, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    have hz : (6 : ℕ) • z = 0 := by
      rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 6) = 0 from rfl, zero_mul]
    exact ⟨6 • r, Prod.ext rfl hz.symm⟩
  exact ⟨hD, hkill, AddSubgroup.le_of_isDivisible_of_nsmul_quotient_eq_zero (by omega) hkill⟩
end PontryaginTorsionAndPairing
