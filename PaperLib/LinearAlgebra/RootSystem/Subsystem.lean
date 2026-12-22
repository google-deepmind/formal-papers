module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic

/-!
# Closed, Additively Closed, and Standard Levi Root Subsystems

Defines symmetric, reflection-closed, additively closed, and standard Levi root subsets `Ψ ⊆ ι`,
characterizes perfect complementarity via restricted perfect pairings, proves Bourbaki's closure
theorem and automatic field complementarity of root and coroot spans, constructs `P.subsystem` with
its Weyl group embedding and induced Levi bases, and exhibits type `A₂` separation witnesses.

## Main declarations
* `RootPairing.IsSymmetricSet`, `RootPairing.IsReflectionClosed`, `RootPairing.IsAddClosed`,
  `RootPairing.IsReflectionClosed.reflectionPermEquiv`,
  `RootPairing.IsAddClosed.isReflectionClosed`
* `LinearMap.isPerfectCompl_iff_isPerfPair_compl₁₂`, `RootPairing.subrootSpan`,
  `RootPairing.subcorootSpan`, `RootPairing.isPerfectCompl_subrootSpan_subcorootSpan`,
  `RootPairing.isPerfectCompl_subrootSpan_subcorootSpan_of_linearOrder`
* `RootPairing.subsystem`, `RootPairing.subsystemWeylGroupHom`,
  `RootPairing.subsystemWeylGroupHom_injective`, `RootPairing.subsystemWeylGroupHom_ofIdx`
* `RootPairing.leviSet`, `RootPairing.Base.IsStandardLevi`,
  `RootPairing.Base.coroot_mem_span_int_iff_mem_leviSet`, `RootPairing.Base.leviBase`
* `RootPairing.a2HighestRootPair`, `RootPairing.not_isStandardLevi_a2HighestRootPair`,
  `RootPairing.isStandardLevi_univ_a2`, `RootPairing.not_isSymmetricSet_a2SimpleSingleton`,
  `RootPairing.not_isReflectionClosed_a2SimpleSingleton`, `RootPairing.not_isAddClosed_a2SimplePair`
-/
public section
open Function Module Set Submodule
noncomputable section

namespace LinearMap
section PerfectCompl
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
private lemma isCompl_dualAnnihilator_of_bijective_compl₁₂ (q : M →ₗ[R] N →ₗ[R] R) [q.IsPerfPair]
    (U : Submodule R M) (V : Submodule R N) (hq : Bijective (q.compl₁₂ U.subtype V.subtype)) :
    IsCompl U (V.dualAnnihilator.map (q.toPerfPair.symm : Dual R N →ₗ[R] M)) := by
  refine IsCompl.of_eq (eq_bot_iff.mpr fun x ⟨hxU, hxV⟩ ↦ ?_) (eq_top_iff.mpr fun m _ ↦ ?_)
  · rcases Submodule.mem_map.mp hxV with ⟨f, hf, rfl⟩
    have h0 : q.compl₁₂ U.subtype V.subtype ⟨q.toPerfPair.symm f, hxU⟩ = 0 := by
      ext ⟨v, hv⟩; simpa using (Submodule.mem_dualAnnihilator _).mp hf v hv
    simpa using congrArg Subtype.val (hq.injective (h0.trans (map_zero _).symm))
  · obtain ⟨u, hu⟩ := hq.surjective ((q m).comp V.subtype)
    refine Submodule.mem_sup.mpr ⟨u.val, u.property, m - u.val, Submodule.mem_map.mpr
      ⟨q.toPerfPair (m - u.val), (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦ ?_,
        q.toPerfPair.symm_apply_apply _⟩, add_sub_cancel _ _⟩
    have huv := DFunLike.congr_fun hu ⟨v, hv⟩
    simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, LinearMap.comp_apply] at huv
    simp [map_sub, huv]

/-- Submodules `U ⊆ M` and `V ⊆ N` are perfectly complementary with respect to `p` iff the
restricted bilinear pairing `p.compl₁₂ U.subtype V.subtype` is perfect. -/
theorem isPerfectCompl_iff_isPerfPair_compl₁₂
    {p : M →ₗ[R] N →ₗ[R] R} [p.IsPerfPair] {U : Submodule R M} {V : Submodule R N} :
    p.IsPerfectCompl U V ↔ (p.compl₁₂ U.subtype V.subtype).IsPerfPair :=
  ⟨fun h ↦ .restrict p U.subtype V.subtype U.injective_subtype V.injective_subtype (by simpa),
   fun h ↦ ⟨isCompl_dualAnnihilator_of_bijective_compl₁₂ p U V h.bijective_left,
     isCompl_dualAnnihilator_of_bijective_compl₁₂ p.flip V U
       ((show p.flip.compl₁₂ V.subtype U.subtype = (p.compl₁₂ U.subtype V.subtype).flip by ext; rfl)
         ▸ h.bijective_right)⟩⟩
end PerfectCompl
end LinearMap

namespace RootPairing
/-! ### Closure predicates on subsets of root indices -/
section ClosurePredicates
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- A subset `Ψ ⊆ ι` of root indices is symmetric if `P.reflectionPerm i i ∈ Ψ` for all `i ∈ Ψ`. -/
def IsSymmetricSet (P : RootPairing ι R M N) (Ψ : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ Ψ → P.reflectionPerm i i ∈ Ψ

/-- A subset `Ψ ⊆ ι` is symmetric iff `P.reflectionPerm i i ∈ Ψ` for every `i ∈ Ψ`. -/
@[simp, grind =] theorem isSymmetricSet_iff {P : RootPairing ι R M N} {Ψ : Set ι} :
    P.IsSymmetricSet Ψ ↔ ∀ ⦃i⦄, i ∈ Ψ → P.reflectionPerm i i ∈ Ψ := (Iff.rfl)

/-- The empty subset of root indices is symmetric. -/
theorem isSymmetricSet_empty (P : RootPairing ι R M N) : P.IsSymmetricSet ∅ := by simp

/-- The full set of root indices is symmetric. -/
theorem isSymmetricSet_univ (P : RootPairing ι R M N) : P.IsSymmetricSet univ := by simp

/-- Symmetry of a root subset is invariant under exchanging roots and coroots. -/
theorem isSymmetricSet_flip_iff {P : RootPairing ι R M N} {Ψ : Set ι} :
    P.flip.IsSymmetricSet Ψ ↔ P.IsSymmetricSet Ψ := (Iff.rfl)

/-- Binary intersection preserves `RootPairing.IsSymmetricSet`. -/
theorem IsSymmetricSet.inter {P : RootPairing ι R M N} {Ψ₁ Ψ₂ : Set ι}
    (h₁ : P.IsSymmetricSet Ψ₁) (h₂ : P.IsSymmetricSet Ψ₂) : P.IsSymmetricSet (Ψ₁ ∩ Ψ₂) :=
  fun _ ⟨hi₁, hi₂⟩ ↦ ⟨h₁ hi₁, h₂ hi₂⟩

/-- Arbitrary set intersection preserves `RootPairing.IsSymmetricSet`. -/
theorem isSymmetricSet_sInter {P : RootPairing ι R M N} {S : Set (Set ι)}
    (hS : ∀ Ψ ∈ S, P.IsSymmetricSet Ψ) : P.IsSymmetricSet (⋂₀ S) :=
  fun _ hi Ψ hΨ ↦ hS Ψ hΨ (hi Ψ hΨ)

/-- Arbitrary indexed intersection preserves `RootPairing.IsSymmetricSet`. -/
theorem isSymmetricSet_iInter {κ : Sort*} {P : RootPairing ι R M N} {f : κ → Set ι}
    (hf : ∀ a, P.IsSymmetricSet (f a)) : P.IsSymmetricSet (⋂ a, f a) :=
  fun _ hi ↦ mem_iInter.mpr fun a ↦ hf a (mem_iInter.mp hi a)

/-- A subset `Ψ ⊆ ι` is reflection-closed if `P.reflectionPerm i j ∈ Ψ` for all `i, j ∈ Ψ`. -/
def IsReflectionClosed (P : RootPairing ι R M N) (Ψ : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ Ψ → ∀ ⦃j⦄, j ∈ Ψ → P.reflectionPerm i j ∈ Ψ

/-- A subset `Ψ ⊆ ι` is reflection-closed iff `P.reflectionPerm i j ∈ Ψ` for all `i, j ∈ Ψ`. -/
@[simp, grind =] theorem isReflectionClosed_iff {P : RootPairing ι R M N} {Ψ : Set ι} :
    P.IsReflectionClosed Ψ ↔ ∀ ⦃i⦄, i ∈ Ψ → ∀ ⦃j⦄, j ∈ Ψ → P.reflectionPerm i j ∈ Ψ := (Iff.rfl)

/-- The empty subset of root indices is reflection-closed. -/
theorem isReflectionClosed_empty (P : RootPairing ι R M N) : P.IsReflectionClosed ∅ := by simp

/-- The full set of root indices is reflection-closed. -/
theorem isReflectionClosed_univ (P : RootPairing ι R M N) : P.IsReflectionClosed univ := by simp

/-- Reflection-closure of a root subset is invariant under exchanging roots and coroots. -/
theorem isReflectionClosed_flip_iff {P : RootPairing ι R M N} {Ψ : Set ι} :
    P.flip.IsReflectionClosed Ψ ↔ P.IsReflectionClosed Ψ := (Iff.rfl)

/-- Every reflection-closed subset of root indices is symmetric. -/
theorem IsReflectionClosed.isSymmetricSet {P : RootPairing ι R M N} {Ψ : Set ι}
    (hΨ : P.IsReflectionClosed Ψ) : P.IsSymmetricSet Ψ := fun _ hi ↦ hΨ hi hi

/-- Binary intersection preserves `RootPairing.IsReflectionClosed`. -/
theorem IsReflectionClosed.inter {P : RootPairing ι R M N} {Ψ₁ Ψ₂ : Set ι}
    (h₁ : P.IsReflectionClosed Ψ₁) (h₂ : P.IsReflectionClosed Ψ₂) :
    P.IsReflectionClosed (Ψ₁ ∩ Ψ₂) := fun _ ⟨hi₁, hi₂⟩ _ ⟨hj₁, hj₂⟩ ↦ ⟨h₁ hi₁ hj₁, h₂ hi₂ hj₂⟩

/-- Arbitrary set intersection preserves `RootPairing.IsReflectionClosed`. -/
theorem isReflectionClosed_sInter {P : RootPairing ι R M N} {S : Set (Set ι)}
    (hS : ∀ Ψ ∈ S, P.IsReflectionClosed Ψ) : P.IsReflectionClosed (⋂₀ S) :=
  fun _ hi _ hj Ψ hΨ ↦ hS Ψ hΨ (hi Ψ hΨ) (hj Ψ hΨ)

/-- Arbitrary indexed intersection preserves `RootPairing.IsReflectionClosed`. -/
theorem isReflectionClosed_iInter {κ : Sort*} {P : RootPairing ι R M N} {f : κ → Set ι}
    (hf : ∀ a, P.IsReflectionClosed (f a)) : P.IsReflectionClosed (⋂ a, f a) :=
  fun _ hi _ hj ↦ mem_iInter.mpr fun a ↦ hf a (mem_iInter.mp hi a) (mem_iInter.mp hj a)

/-- Restricted involutive reflection permutation on a reflection-closed root subset `Ψ`. -/
def IsReflectionClosed.reflectionPermEquiv {P : RootPairing ι R M N} {Ψ : Set ι}
    (hΨ : P.IsReflectionClosed Ψ) (i : Ψ) : Ψ ≃ Ψ :=
  { toFun := fun j ↦ ⟨P.reflectionPerm i.val j.val, hΨ i.property j.property⟩
    invFun := fun j ↦ ⟨P.reflectionPerm i.val j.val, hΨ i.property j.property⟩
    left_inv := fun j ↦ Subtype.ext (P.reflectionPerm_self i.val j.val)
    right_inv := fun j ↦ Subtype.ext (P.reflectionPerm_self i.val j.val) }

/-- Coercing `hΨ.reflectionPermEquiv i j` to `ι` yields `P.reflectionPerm i.1 j.1`. -/
@[simp, grind =] theorem IsReflectionClosed.coe_reflectionPermEquiv_apply
    {P : RootPairing ι R M N} {Ψ : Set ι} (hΨ : P.IsReflectionClosed Ψ) (i j : Ψ) :
    (hΨ.reflectionPermEquiv i j : ι) = P.reflectionPerm i.val j.val := (rfl)

/-- The restricted reflection permutation `hΨ.reflectionPermEquiv i` is its own inverse. -/
@[simp] theorem IsReflectionClosed.reflectionPermEquiv_symm
    {P : RootPairing ι R M N} {Ψ : Set ι} (hΨ : P.IsReflectionClosed Ψ) (i : Ψ) :
    (hΨ.reflectionPermEquiv i).symm = hΨ.reflectionPermEquiv i := (rfl)

/-- `Ψ ⊆ ι` is additively closed if `P.root k = P.root i + P.root j` (`i, j ∈ Ψ`) gives `k ∈ Ψ`. -/
def IsAddClosed (P : RootPairing ι R M N) (Ψ : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ Ψ → ∀ ⦃j⦄, j ∈ Ψ → ∀ ⦃k⦄, P.root k = P.root i + P.root j → k ∈ Ψ

/-- `Ψ ⊆ ι` is additively closed iff `P.root k = P.root i + P.root j` (`i, j ∈ Ψ`) gives `k ∈ Ψ`. -/
@[simp, grind =] theorem isAddClosed_iff {P : RootPairing ι R M N} {Ψ : Set ι} : P.IsAddClosed Ψ ↔
    ∀ ⦃i⦄, i ∈ Ψ → ∀ ⦃j⦄, j ∈ Ψ → ∀ ⦃k⦄, P.root k = P.root i + P.root j → k ∈ Ψ := (Iff.rfl)

/-- The empty subset of root indices is additively closed. -/
theorem isAddClosed_empty (P : RootPairing ι R M N) : P.IsAddClosed ∅ := by simp

/-- The full set of root indices is additively closed. -/
theorem isAddClosed_univ (P : RootPairing ι R M N) : P.IsAddClosed univ := by simp

/-- Binary intersection preserves `RootPairing.IsAddClosed`. -/
theorem IsAddClosed.inter {P : RootPairing ι R M N} {Ψ₁ Ψ₂ : Set ι}
    (h₁ : P.IsAddClosed Ψ₁) (h₂ : P.IsAddClosed Ψ₂) : P.IsAddClosed (Ψ₁ ∩ Ψ₂) :=
  fun _ ⟨hi₁, hi₂⟩ _ ⟨hj₁, hj₂⟩ _ hk ↦ ⟨h₁ hi₁ hj₁ hk, h₂ hi₂ hj₂ hk⟩

/-- Arbitrary set intersection preserves `RootPairing.IsAddClosed`. -/
theorem isAddClosed_sInter {P : RootPairing ι R M N} {S : Set (Set ι)}
    (hS : ∀ Ψ ∈ S, P.IsAddClosed Ψ) : P.IsAddClosed (⋂₀ S) :=
  fun _ hi _ hj _ hk Ψ hΨ ↦ hS Ψ hΨ (hi Ψ hΨ) (hj Ψ hΨ) hk

/-- Arbitrary indexed intersection preserves `RootPairing.IsAddClosed`. -/
theorem isAddClosed_iInter {κ : Sort*} {P : RootPairing ι R M N} {f : κ → Set ι}
    (hf : ∀ a, P.IsAddClosed (f a)) : P.IsAddClosed (⋂ a, f a) :=
  fun _ hi _ hj _ hk ↦ mem_iInter.mpr fun a ↦ hf a (mem_iInter.mp hi a) (mem_iInter.mp hj a) hk

private lemma mem_of_nsmul_add_mem_aux {P : RootPairing ι R M N} {Ψ : Set ι}
    (hAdd : P.IsAddClosed Ψ) {i j : ι} (hi : i ∈ Ψ) (hj : j ∈ Ψ) :
    ∀ n : ℕ, (∀ m ≤ n, P.root j + m • P.root i ∈ range P.root) →
      ∀ ⦃k⦄, P.root k = P.root j + n • P.root i → k ∈ Ψ
  | 0, _, k, hk => P.root.injective (by simpa using hk) ▸ hj
  | n + 1, hchain, k, hk => by
    obtain ⟨l, hl⟩ := hchain n (Nat.le_succ n)
    exact hAdd (mem_of_nsmul_add_mem_aux hAdd hi hj n
      (fun m hm ↦ hchain m (hm.trans (Nat.le_succ n))) hl) hi
      (by rw [hk, hl, add_nsmul, one_nsmul, add_assoc])

/-- **Bourbaki's closure theorem**: in a finite crystallographic reduced root pairing over an
integral domain of characteristic zero, every symmetric additively closed subset is closed. -/
theorem IsAddClosed.isReflectionClosed {P : RootPairing ι R M N}
    [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {Ψ : Set ι}
    (hSymm : P.IsSymmetricSet Ψ) (hAdd : P.IsAddClosed Ψ) : P.IsReflectionClosed Ψ := by
  intro i hi j hj; by_cases hlin : LinearIndependent R ![P.root i, P.root j]
  · let m : ℤ := P.pairingIn ℤ j i
    have hrefl : P.root (P.reflectionPerm i j) = P.root j - m • P.root i := by
      rw [root_reflectionPerm, reflection_apply_root' ℤ]
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
      have hrefl' : P.root (P.reflectionPerm i j) = P.root j - n • P.root i := by
        rw [hrefl, hn, natCast_zsmul]
      have hn_le := (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hlin).mp ⟨_, hrefl'⟩
      refine mem_of_nsmul_add_mem_aux hAdd (hSymm hi) hj n (fun t ht ↦ ?_)
        (by simpa [sub_eq_add_neg] using hrefl')
      simpa [sub_eq_add_neg] using
        (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hlin).mpr (ht.trans hn_le)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm.le)
      have hrefl' : P.root (P.reflectionPerm i j) = P.root j + n • P.root i := by
        rw [hrefl, neg_eq_iff_eq_neg.mp hn, neg_zsmul, sub_neg_eq_add, natCast_zsmul]
      have hn_le := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hlin).mp ⟨_, hrefl'⟩
      exact mem_of_nsmul_add_mem_aux hAdd hi hj n
        (fun t ht ↦ (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hlin).mpr (ht.trans hn_le))
        hrefl'
  · rcases IsReduced.eq_or_eq_neg (P := P) j i (by rwa [LinearIndependent.pair_symm_iff]) with h | h
    · obtain rfl : j = i := P.root.injective h; exact hSymm hi
    · rwa [P.root_eq_neg_iff.mp h, P.reflectionPerm_self]
end ClosurePredicates
/-! ### Subspace spans, automatic perfect complementarity, and induced root subsystems -/
section SubrootSpan
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
/-- The `S`-submodule of `M` spanned by the roots indexed by `Ψ ⊆ ι`. -/
def subrootSpan (S : Type*) [Semiring S] [Module S M] (Ψ : Set ι) : Submodule S M :=
  span S (P.root '' Ψ)

/-- Definitional characterization of `RootPairing.subrootSpan`. -/
theorem subrootSpan_def (S : Type*) [Semiring S] [Module S M] (Ψ : Set ι) :
    P.subrootSpan S Ψ = span S (P.root '' Ψ) := (rfl)

/-- The `S`-submodule of `N` spanned by the coroots indexed by `Ψ ⊆ ι`. -/
def subcorootSpan (S : Type*) [Semiring S] [Module S N] (Ψ : Set ι) : Submodule S N :=
  span S (P.coroot '' Ψ)

/-- Definitional characterization of `RootPairing.subcorootSpan`. -/
theorem subcorootSpan_def (S : Type*) [Semiring S] [Module S N] (Ψ : Set ι) :
    P.subcorootSpan S Ψ = span S (P.coroot '' Ψ) := (rfl)

/-- Every root indexed by `i ∈ Ψ` belongs to `P.subrootSpan S Ψ`. -/
@[simp] theorem root_mem_subrootSpan (S : Type*) [Semiring S] [Module S M] {Ψ : Set ι} {i : ι}
    (hi : i ∈ Ψ) : P.root i ∈ P.subrootSpan S Ψ := subset_span ⟨i, hi, rfl⟩

/-- Every coroot indexed by `i ∈ Ψ` belongs to `P.subcorootSpan S Ψ`. -/
@[simp] theorem coroot_mem_subcorootSpan (S : Type*) [Semiring S] [Module S N] {Ψ : Set ι} {i : ι}
    (hi : i ∈ Ψ) : P.coroot i ∈ P.subcorootSpan S Ψ := subset_span ⟨i, hi, rfl⟩

/-- The `S`-span of roots indexed by the empty set is `⊥`. -/
@[simp] theorem subrootSpan_empty (S : Type*) [Semiring S] [Module S M] :
    P.subrootSpan S ∅ = ⊥ := by simp [subrootSpan]

/-- The `S`-span of coroots indexed by the empty set is `⊥`. -/
@[simp] theorem subcorootSpan_empty (S : Type*) [Semiring S] [Module S N] :
    P.subcorootSpan S ∅ = ⊥ := by simp [subcorootSpan]

/-- The `S`-span of roots indexed by `Set.univ` equals `P.rootSpan S`. -/
@[simp] theorem subrootSpan_univ (S : Type*) [CommRing S] [Module S M] :
    P.subrootSpan S univ = P.rootSpan S := by simp [subrootSpan]

/-- The `S`-span of coroots indexed by `Set.univ` equals `P.corootSpan S`. -/
@[simp] theorem subcorootSpan_univ (S : Type*) [CommRing S] [Module S N] :
    P.subcorootSpan S univ = P.corootSpan S := by simp [subcorootSpan]
end SubrootSpan
section FieldComplementarity
private lemma rootForm_self_eq_zero_of_coroot'_eq_zero {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) [Fintype ι] [P.IsAnisotropic]
    {I₀ : Set ι} {x : M} (hx : x ∈ span K (P.root '' I₀)) (hcor : ∀ i ∈ I₀, P.coroot' i x = 0) :
    P.RootForm x x = 0 :=
  Submodule.span_induction (p := fun y _ ↦ P.RootForm x y = 0)
    (by rintro _ ⟨i, hi, rfl⟩
        simpa [toInvariantForm_form, hcor i hi] using P.toInvariantForm.two_mul_apply_root x i)
    (by simp) (fun _ _ _ _ hy hz ↦ by simp [hy, hz]) (fun _ _ _ hy ↦ by simp [hy]) hx

private def subspanBasis {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {I₀ : Set ι} [Fintype I₀] {f : ι → V} (hfU : ∀ i : I₀, f i.val ∈ U)
    (hlin : LinearIndepOn K f I₀) (hspan : span K (f '' I₀) = U) : Basis I₀ K U :=
  let v : I₀ → U := fun i ↦ ⟨f i.val, hfU i⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp U.subtype hlin
  Basis.mk hv fun ⟨x, hx⟩ _ ↦ by
    rw [← hspan, image_eq_range] at hx; obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hx
    exact (mem_span_range_iff_exists_fun K).mpr ⟨c, Subtype.ext (by simp [v])⟩

private lemma isPerfectCompl_subrootSpan_of_anisotropic
    {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) [Fintype ι] [P.IsAnisotropic]
    (hvanish : ∀ (I₀ : Set ι), LinearIndepOn K P.root I₀ →
      ∀ x ∈ span K (P.root '' I₀), (∀ i ∈ I₀, P.coroot' i x = 0) → x = 0) (Ψ : Set ι) :
    P.toLinearMap.IsPerfectCompl (P.subrootSpan K Ψ) (P.subcorootSpan K Ψ) := by
  classical
  rw [LinearMap.isPerfectCompl_iff_isPerfPair_compl₁₂]
  have : FiniteDimensional K (P.subrootSpan K Ψ) := .span_of_finite K ((toFinite Ψ).image P.root)
  have : FiniteDimensional K (P.subcorootSpan K Ψ) :=
    .span_of_finite K ((toFinite Ψ).image P.coroot)
  obtain ⟨s, hsΨ, hspanM, hlinM⟩ := exists_linearIndependent K (P.root '' Ψ)
  let I₀ : Set ι := Ψ ∩ P.root ⁻¹' s
  have himg_root : P.root '' I₀ = s := Subset.antisymm (by rintro _ ⟨_, ⟨-, hs⟩, rfl⟩; exact hs)
    fun x hx ↦ by obtain ⟨i, hiΨ, rfl⟩ := hsΨ hx; exact ⟨i, ⟨hiΨ, hx⟩, rfl⟩
  have hlin_root : LinearIndepOn K P.root I₀ :=
    hlinM.comp (fun i : I₀ ↦ ⟨P.root i.val, himg_root ▸ ⟨i.val, i.property, rfl⟩⟩)
      fun _ _ hij ↦ Subtype.ext (P.root.injective (congrArg Subtype.val hij))
  have hspan_root : span K (P.root '' I₀) = P.subrootSpan K Ψ := by rw [himg_root, hspanM]; rfl
  have hspan_coroot : span K (P.coroot '' I₀) = P.subcorootSpan K Ψ := by
    refine le_antisymm (span_mono (image_mono inter_subset_left))
      (span_le.mpr fun _ ⟨k, hkΨ, h⟩ ↦ ?_)
    subst h; have hk_mem : P.root k ∈ span K (P.root '' I₀) :=
      hspan_root.symm ▸ subset_span ⟨k, hkΨ, rfl⟩
    have hpol_mem : (2 : K) • P.Polarization (P.root k) ∈ span K (P.coroot '' I₀) := by
      refine Submodule.span_induction (p := fun x _ ↦ (2 : K) • P.Polarization x ∈ _) ?_ (by simp)
        (fun _ _ _ _ hy hz ↦ by rw [map_add, smul_add]; exact add_mem hy hz)
        (fun c _ _ hy ↦ by rw [map_smul, smul_comm]; exact smul_mem _ c hy) hk_mem
      rintro _ ⟨j, hjI₀, rfl⟩
      have h2 : (2 : K) • P.Polarization (P.root j) =
          P.RootForm (P.root j) (P.root j) • P.coroot j := by
        simpa [two_smul] using (P.rootForm_self_smul_coroot j).symm
      exact h2 ▸ smul_mem _ _ (subset_span ⟨j, hjI₀, rfl⟩)
    have hlen_ne : P.RootForm (P.root k) (P.root k) ≠ 0 := IsAnisotropic.rootForm_root_ne_zero k
    have h2 : P.RootForm (P.root k) (P.root k) • P.coroot k = (2 : K) • P.Polarization (P.root k) :=
      by simpa [two_smul] using P.rootForm_self_smul_coroot k
    rw [← inv_smul_smul₀ hlen_ne (P.coroot k), h2]; exact smul_mem _ _ hpol_mem
  have : Fintype I₀ := I₀.toFinite.fintype
  let bM := subspanBasis (fun i : I₀ ↦ P.root_mem_subrootSpan K i.property.1) hlin_root hspan_root
  let bN := subspanBasis (fun i : I₀ ↦ P.coroot_mem_subcorootSpan K i.property.1)
    (P.linearIndepOn_coroot_iff.mpr hlin_root) hspan_coroot
  have hinj : Injective (P.toLinearMap.compl₁₂ (P.subrootSpan K Ψ).subtype
      (P.subcorootSpan K Ψ).subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    refine fun x hx ↦
      Subtype.ext (hvanish I₀ hlin_root x.val (hspan_root.symm ▸ x.property) fun i hi ↦ ?_)
    simpa using DFunLike.congr_fun (LinearMap.mem_ker.mp hx)
      ⟨P.coroot i, P.coroot_mem_subcorootSpan K hi.1⟩
  have hfin : Module.finrank K (P.subrootSpan K Ψ) =
      Module.finrank K (Dual K (P.subcorootSpan K Ψ)) := by
    rw [Module.finrank_eq_card_basis bM, Subspace.dual_finrank_eq, Module.finrank_eq_card_basis bN]
  exact .of_bijective _
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Over a field `K` of characteristic zero, the `K`-spans of the roots and coroots of any subset
`Ψ ⊆ ι` of a finite crystallographic root pairing are automatically perfectly complementary. -/
theorem isPerfectCompl_subrootSpan_subcorootSpan {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) [Finite ι] [P.IsCrystallographic] (Ψ : Set ι) :
    P.toLinearMap.IsPerfectCompl (P.subrootSpan K Ψ) (P.subcorootSpan K Ψ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine isPerfectCompl_subrootSpan_of_anisotropic P (fun I₀ hlin x hx hcor ↦ ?_) Ψ
  have : Fintype I₀ := I₀.toFinite.fintype
  let G : Matrix I₀ I₀ ℚ := Matrix.of fun i j ↦ P.pairingIn ℚ i.val j.val
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  have : IsScalarTower ℚ K M := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module ℚ N := Module.compHom N (algebraMap ℚ K)
  have : IsScalarTower ℚ K N := .of_algebraMap_smul fun _ _ ↦ rfl
  have hG_det : G.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨q, hq_ne, hq⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    let v : P.rootSpan ℚ := ∑ i : I₀, q i • P.rootSpanMem ℚ i.val
    have hv_val : (v : M) = ∑ i : I₀, (algebraMap ℚ K (q i)) • P.root i.val :=
      (by simp [v] : (v : M) = ∑ i : I₀, q i • P.root i.val).trans <| Finset.sum_congr rfl fun i _ ↦
        (IsScalarTower.algebraMap_smul K (q i) (P.root i.val)).symm
    have hv_pair : ∀ j ∈ I₀, P.coroot' j (v : M) = 0 := fun j hjI₀ ↦ by
      have hjK : algebraMap ℚ K (∑ i : I₀, q i * P.pairingIn ℚ i.val j) = 0 := by
        rw [show (∑ i : I₀, q i * P.pairingIn ℚ i.val j) = 0 from congrFun hq ⟨j, hjI₀⟩, map_zero]
      rw [hv_val, map_sum]; simpa [← P.algebraMap_pairingIn ℚ] using hjK
    have hvQ_form : (P.posRootForm ℚ).posForm v v = 0 :=
      FaithfulSMul.algebraMap_injective ℚ K <| (P.algebraMap_posRootForm_posForm ℚ v v).trans
        ((P.rootForm_self_eq_zero_of_coroot'_eq_zero
          (hv_val ▸ sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i.val, i.property, rfl⟩))
          hv_pair).trans (map_zero _).symm)
    have hv0 : v = 0 := by
      by_contra hv_ne; exact (P.posRootForm_posForm_pos_of_ne_zero ℚ hv_ne).ne' hvQ_form
    exact hq_ne (funext (Fintype.linearIndependent_iff.mp (hlin.restrict_scalars' ℚ) q
      (by simpa [v] using congrArg Subtype.val hv0)))
  rw [image_eq_range] at hx; obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  let GK : Matrix I₀ I₀ K := G.map (algebraMap ℚ K)
  have hGK_det : GK.det ≠ 0 := by
    rwa [show GK.det = algebraMap ℚ K G.det from (RingHom.map_det (algebraMap ℚ K) G).symm,
      ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
  have hcG : Matrix.vecMul c GK = 0 := by
    ext j; have hj := hcor j.val j.property
    simp only [map_sum, map_smul, root_coroot'_eq_pairing, smul_eq_mul] at hj
    simp only [Matrix.vecMul, dotProduct, GK, G, Matrix.map_apply, Matrix.of_apply,
      P.algebraMap_pairingIn ℚ, Pi.zero_apply]; exact hj
  have hc0 : c = 0 := by
    by_contra hc_ne; exact hGK_det (Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hc_ne, hcG⟩)
  simp [hc0]

/-- Over any linearly ordered field `K`, the `K`-spans of the roots and coroots of any subset
`Ψ ⊆ ι` of a finite root pairing are automatically perfectly complementary. -/
theorem isPerfectCompl_subrootSpan_subcorootSpan_of_linearOrder
    {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) [Finite ι] (Ψ : Set ι) :
    P.toLinearMap.IsPerfectCompl (P.subrootSpan K Ψ) (P.subcorootSpan K Ψ) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine isPerfectCompl_subrootSpan_of_anisotropic P (fun I₀ _ x hx hcor ↦ ?_) Ψ
  by_contra hx0; exact (P.rootForm_pos_of_ne_zero (span_mono (image_subset_range _ _) hx) hx0).ne'
    (P.rootForm_self_eq_zero_of_coroot'_eq_zero hx hcor)
end FieldComplementarity
section Subsystem
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {Ψ : Set ι}
private def subsystemWeylSubgroup (Ψ : Set ι) : Subgroup (Aut P) :=
  Subgroup.closure (range fun i : Ψ ↦ Equiv.reflection P i.val)

open scoped Pointwise in
private lemma subsystemWeylSubgroup_toSubmonoid (Ψ : Set ι) :
    (subsystemWeylSubgroup P Ψ).toSubmonoid =
      Submonoid.closure (range fun i : Ψ ↦ Equiv.reflection P i.val) := by
  have hinv : (range fun i : Ψ ↦ Equiv.reflection P i.val)⁻¹ =
      range fun i : Ψ ↦ Equiv.reflection P i.val := by ext; simp [← inv_eq_iff_eq_inv]
  rw [subsystemWeylSubgroup, Subgroup.closure_toSubmonoid, hinv, union_self]

private lemma map_mem_span_image {V : Type*} [AddCommGroup V] [Module R V] {v : ι → V}
    (f : V →ₗ[R] V) (hf : ∀ j ∈ Ψ, f (v j) ∈ span R (v '' Ψ)) :
    ∀ x ∈ span R (v '' Ψ), f x ∈ span R (v '' Ψ) := fun _ hx ↦
  Submodule.span_induction (by rintro _ ⟨j, hj, rfl⟩; exact hf j hj) (by simp)
    (fun _ _ _ _ hy hz ↦ by rw [map_add]; exact add_mem hy hz)
    (fun c _ _ hy ↦ by rw [map_smul]; exact smul_mem _ c hy) hx

private lemma subsystemWeyl_invariant (hΨ : P.IsReflectionClosed Ψ) {g : Aut P}
    (hg : g ∈ subsystemWeylSubgroup P Ψ) :
    (∀ x ∈ P.subrootSpan R Ψ, g.weightEquiv x ∈ P.subrootSpan R Ψ) ∧
    (∀ y ∈ P.subcorootSpan R Ψ, g.coweightEquiv y ∈ P.subcorootSpan R Ψ) ∧
    (∀ j ∈ Ψ, g.indexEquiv j ∈ Ψ) ∧ ∀ x ∈ (P.subcorootSpan R Ψ).dualAnnihilator.map
      (P.toLinearMap.toPerfPair.symm : Dual R N →ₗ[R] M), g.weightEquiv x = x := by
  have hg' : g ∈ Submonoid.closure (range fun i : Ψ ↦ Equiv.reflection P i.val) := by
    rwa [← subsystemWeylSubgroup_toSubmonoid]
  refine Submonoid.closure_induction ?_ ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ _ ↦ rfl⟩
    (fun g₁ g₂ _ _ ih₁ ih₂ ↦ ⟨fun x hx ↦ ih₁.1 _ (ih₂.1 x hx), fun y hy ↦ ih₂.2.1 _ (ih₁.2.1 y hy),
       fun j hj ↦ ih₁.2.2.1 _ (ih₂.2.2.1 j hj), fun x hx ↦
         show g₁.weightEquiv (g₂.weightEquiv x) = x by rw [ih₂.2.2.2 x hx, ih₁.2.2.2 x hx]⟩) hg'
  rintro _ ⟨i, rfl⟩
  refine ⟨map_mem_span_image (P.reflection i.val).toLinearMap fun j hj ↦
      P.root_reflectionPerm i.val j ▸ subset_span ⟨_, hΨ i.property hj, rfl⟩,
    map_mem_span_image (P.coreflection i.val).toLinearMap fun j hj ↦
      P.coroot_reflectionPerm i.val j ▸ subset_span ⟨_, hΨ i.property hj, rfl⟩,
    fun j hj ↦ hΨ i.property hj, fun x hx ↦ ?_⟩
  rcases Submodule.mem_map.mp hx with ⟨f, hf, rfl⟩
  have h0 : P.coroot' i.val (P.toLinearMap.toPerfPair.symm f) = 0 := by
    change P.toLinearMap (P.toLinearMap.toPerfPair.symm f) (P.coroot i.val) = 0
    rw [LinearMap.apply_symm_toPerfPair_self]
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (subset_span ⟨i.val, i.property, rfl⟩)
  exact show P.reflection i.val (P.toLinearMap.toPerfPair.symm f) = _ by simp [reflection_apply, h0]

private lemma subsystemWeylSubgroup_le_weylGroup (Ψ : Set ι) :
    subsystemWeylSubgroup P Ψ ≤ P.weylGroup :=
  Subgroup.closure_le _ |>.mpr <| by rintro _ ⟨i, rfl⟩; exact P.reflection_mem_weylGroup i.val
section FixedSubsystem
variable (hΨ : P.IsReflectionClosed Ψ)
  (hCompl : P.toLinearMap.IsPerfectCompl (P.subrootSpan R Ψ) (P.subcorootSpan R Ψ))
/-- The root system induced on `(P.subrootSpan R Ψ, P.subcorootSpan R Ψ)` by a reflection-closed
root subset `Ψ ⊆ ι` whose root and coroot `R`-spans are perfectly complementary. -/
def subsystem : RootPairing Ψ R (P.subrootSpan R Ψ) (P.subcorootSpan R Ψ) where
  toLinearMap := P.toLinearMap.compl₁₂ (P.subrootSpan R Ψ).subtype (P.subcorootSpan R Ψ).subtype
  isPerfPair_toLinearMap := .restrict P.toLinearMap
    (P.subrootSpan R Ψ).subtype (P.subcorootSpan R Ψ).subtype
    (P.subrootSpan R Ψ).injective_subtype (P.subcorootSpan R Ψ).injective_subtype
    (by simpa [subrootSpan_def, subcorootSpan_def] using hCompl)
  root := ⟨fun i ↦ ⟨P.root i.val, P.root_mem_subrootSpan R i.property⟩,
    fun _ _ h ↦ Subtype.ext (P.root.injective (congrArg Subtype.val h))⟩
  coroot := ⟨fun i ↦ ⟨P.coroot i.val, P.coroot_mem_subcorootSpan R i.property⟩,
    fun _ _ h ↦ Subtype.ext (P.coroot.injective (congrArg Subtype.val h))⟩
  root_coroot_two i := P.root_coroot_two i.val
  reflectionPerm := hΨ.reflectionPermEquiv
  reflectionPerm_root i j := Subtype.ext (P.reflectionPerm_root i.val j.val)
  reflectionPerm_coroot i j := Subtype.ext (P.reflectionPerm_coroot i.val j.val)

/-- The bilinear pairing of `P.subsystem hΨ hCompl` restricts `P.toLinearMap`. -/
@[simp, grind =] theorem subsystem_toLinearMap_apply
    (x : P.subrootSpan R Ψ) (y : P.subcorootSpan R Ψ) :
    (P.subsystem hΨ hCompl).toLinearMap x y = P.toLinearMap x.val y.val := (rfl)

/-- Coercing a root of `P.subsystem hΨ hCompl` to `M` recovers `P.root i.1`. -/
@[simp, grind =] theorem coe_subsystem_root (i : Ψ) :
    ((P.subsystem hΨ hCompl).root i : M) = P.root i.val := (rfl)

/-- Coercing a coroot of `P.subsystem hΨ hCompl` to `N` recovers `P.coroot i.1`. -/
@[simp, grind =] theorem coe_subsystem_coroot (i : Ψ) :
    ((P.subsystem hΨ hCompl).coroot i : N) = P.coroot i.val := (rfl)

/-- Pairings in `P.subsystem hΨ hCompl` agree with pairings in `P`. -/
@[simp, grind =] theorem subsystem_pairing (i j : Ψ) :
    (P.subsystem hΨ hCompl).pairing i j = P.pairing i.val j.val := (rfl)

/-- Reflection permutations of `P.subsystem hΨ hCompl` equal `hΨ.reflectionPermEquiv`. -/
@[simp, grind =] theorem subsystem_reflectionPerm_eq (i : Ψ) :
    (P.subsystem hΨ hCompl).reflectionPerm i = hΨ.reflectionPermEquiv i := (rfl)

/-- Coercing a subsystem reflection applied to `x` to `M` yields `P.reflection i.1 x.1`. -/
@[simp, grind =] theorem coe_subsystem_reflection_apply (i : Ψ) (x : P.subrootSpan R Ψ) :
    ((P.subsystem hΨ hCompl).reflection i x : M) = P.reflection i.val x.val := (rfl)

/-- Coercing a subsystem coreflection applied to `y` to `N` yields `P.coreflection i.1 y.1`. -/
@[simp, grind =] theorem coe_subsystem_coreflection_apply (i : Ψ) (y : P.subcorootSpan R Ψ) :
    ((P.subsystem hΨ hCompl).coreflection i y : N) = P.coreflection i.val y.val := (rfl)

/-- `P.subsystem hΨ hCompl` spans its ambient submodules, hence is a root system. -/
instance instIsRootSystemSubsystem : (P.subsystem hΨ hCompl).IsRootSystem where
  span_root_eq_top := eq_top_iff.mpr fun ⟨_, hx⟩ _ ↦ Submodule.span_induction
    (fun _ ⟨i, hi, h⟩ ↦ by subst h; exact subset_span ⟨⟨i, hi⟩, rfl⟩) (zero_mem _)
    (fun _ _ _ _ ↦ add_mem) (fun c _ _ ↦ smul_mem _ c) hx
  span_coroot_eq_top := eq_top_iff.mpr fun ⟨_, hy⟩ _ ↦ Submodule.span_induction
    (fun _ ⟨i, hi, h⟩ ↦ by subst h; exact subset_span ⟨⟨i, hi⟩, rfl⟩) (zero_mem _)
    (fun _ _ _ _ ↦ add_mem) (fun c _ _ ↦ smul_mem _ c) hy

/-- The induced root system `P.subsystem hΨ hCompl` inherits `S`-valued pairings from `P`. -/
instance instIsValuedInSubsystem {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.subsystem hΨ hCompl).IsValuedIn S where exists_value i j := P.exists_value i.val j.val

/-- `S`-valued pairings in `P.subsystem hΨ hCompl` agree with those in `P`. -/
@[simp] theorem subsystem_pairingIn (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [P.IsValuedIn S] (i j : Ψ) :
    (P.subsystem hΨ hCompl).pairingIn S i j = P.pairingIn S i.val j.val :=
  FaithfulSMul.algebraMap_injective S R <|
    ((P.subsystem hΨ hCompl).algebraMap_pairingIn S i j).trans
      (P.algebraMap_pairingIn S i.val j.val).symm

/-- The induced root system `P.subsystem hΨ hCompl` inherits reducedness from `P`. -/
instance instIsReducedSubsystem [P.IsReduced] : (P.subsystem hΨ hCompl).IsReduced where
  eq_or_eq_neg i j hdep := (IsReduced.eq_or_eq_neg (P := P) i.val j.val fun hli ↦ hdep <|
    LinearIndependent.of_comp (P.subrootSpan R Ψ).subtype <| by
      convert hli using 1; ext k; fin_cases k <;> rfl).imp Subtype.ext Subtype.ext

private def restrictToSubsystemEndHom :
    subsystemWeylSubgroup P Ψ →* End (P.subsystem hΨ hCompl) where
  toFun g :=
    have hg := subsystemWeyl_invariant P hΨ g.property
    have hg_inv := subsystemWeyl_invariant P hΨ g⁻¹.property
    { weightMap := g.val.weightEquiv.toLinearMap.restrict hg.1
      coweightMap := g.val.coweightEquiv.toLinearMap.restrict hg.2.1
      indexEquiv := { toFun := fun j ↦ ⟨g.val.indexEquiv j.val, hg.2.2.1 j.val j.property⟩
                      invFun := fun j ↦ ⟨g⁻¹.val.indexEquiv j.val, hg_inv.2.2.1 j.val j.property⟩
                      left_inv := fun j ↦ Subtype.ext (by
                        change (Equiv.indexHom P g.val⁻¹ * Equiv.indexHom P g.val) j.val = j.val
                        rw [← map_mul, inv_mul_cancel, map_one, _root_.Equiv.Perm.one_apply])
                      right_inv := fun j ↦ Subtype.ext (by
                        change (Equiv.indexHom P g.val * Equiv.indexHom P g.val⁻¹) j.val = j.val
                        rw [← map_mul, mul_inv_cancel, map_one, _root_.Equiv.Perm.one_apply]) }
      weight_coweight_transpose := by
        ext ⟨y, _⟩ ⟨x, _⟩; simpa [subsystem] using g.val.toLinearMap_weightEquiv x y
      root_weightMap := by ext j; exact Hom.root_weightMap_apply P P j.val g.val.toHom
      coroot_coweightMap := by ext j; exact Hom.coroot_coweightMap_apply P P j.val g.val.toHom }
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

private def restrictToSubsystemHom :
    subsystemWeylSubgroup P Ψ →* Aut (P.subsystem hΨ hCompl) :=
  ((Equiv.toEndUnit (P.subsystem hΨ hCompl)).symm.toMonoidHom.comp
    (Units.map (restrictToSubsystemEndHom P hΨ hCompl))).comp toUnits.toMonoidHom

private lemma restrictToSubsystemHom_injective :
    Injective (restrictToSubsystemHom P hΨ hCompl) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
  have hinv := subsystemWeyl_invariant P hΨ g.property
  have hw_sub : ∀ x ∈ P.subrootSpan R Ψ, g.val.weightEquiv x = x := fun x hx ↦
    congrArg (fun e : Aut (P.subsystem hΨ hCompl) ↦ (e.weightMap ⟨x, hx⟩).val)
      (MonoidHom.mem_ker.mp hg)
  have hw_all : Equiv.weightHom P g.val = 1 := by
    ext m; obtain ⟨u, v, hu, hv, rfl⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.mp hCompl.isCompl_left.codisjoint m
    exact show g.val.weightEquiv (u + v) = u + v by rw [map_add, hw_sub u hu, hinv.2.2.2 v hv]
  exact Subtype.ext (Equiv.weightHom_injective P (hw_all.trans (map_one _).symm))

private lemma restrictToSubsystemHom_reflection (i : Ψ) :
    restrictToSubsystemHom P hΨ hCompl ⟨Equiv.reflection P i.val, Subgroup.subset_closure ⟨i,
      rfl⟩⟩ =
      Equiv.reflection (P.subsystem hΨ hCompl) i := by
  refine Equiv.ext ?_ ?_ ?_ <;> { ext ⟨_, _⟩; rfl }

private lemma range_restrictToSubsystemHom :
    (restrictToSubsystemHom P hΨ hCompl).range = (P.subsystem hΨ hCompl).weylGroup := by
  refine le_antisymm ?_ (by rw [weylGroup, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact
    ⟨⟨_, Subgroup.subset_closure ⟨i, rfl⟩⟩, restrictToSubsystemHom_reflection P hΨ hCompl i⟩)
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  have hg' : g ∈ Submonoid.closure (range fun i : Ψ ↦ Equiv.reflection P i.val) := by
    rwa [← subsystemWeylSubgroup_toSubmonoid]
  refine Submonoid.closure_induction (motive := fun g hg' ↦ restrictToSubsystemHom P hΨ hCompl
        ⟨g, by rwa [← Subgroup.mem_toSubmonoid, subsystemWeylSubgroup_toSubmonoid]⟩ ∈
          (P.subsystem hΨ hCompl).weylGroup)
    (by rintro _ ⟨i, rfl⟩; rw [restrictToSubsystemHom_reflection]
        exact (P.subsystem hΨ hCompl).reflection_mem_weylGroup i)
    ((map_one (restrictToSubsystemHom P hΨ hCompl)).symm ▸ one_mem _)
    (fun g₁ g₂ hg₁ hg₂ ih₁ ih₂ ↦ (map_mul (restrictToSubsystemHom P hΨ hCompl)
      (⟨g₁, by rwa [← Subgroup.mem_toSubmonoid, subsystemWeylSubgroup_toSubmonoid]⟩ :
        subsystemWeylSubgroup P Ψ)
      ⟨g₂, by rwa [← Subgroup.mem_toSubmonoid, subsystemWeylSubgroup_toSubmonoid]⟩).symm ▸
      mul_mem ih₁ ih₂) hg'

private def subsystemWeylGroupEquiv :
    subsystemWeylSubgroup P Ψ ≃* (P.subsystem hΨ hCompl).weylGroup :=
  (MulEquiv.ofBijective (restrictToSubsystemHom P hΨ hCompl).rangeRestrict
    ⟨fun _ _ h ↦ restrictToSubsystemHom_injective P hΨ hCompl (congrArg Subtype.val h),
     (restrictToSubsystemHom P hΨ hCompl).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_restrictToSubsystemHom P hΨ hCompl))

/-- Canonical group homomorphism from the Weyl group of `P.subsystem hΨ hCompl` into `P.weylGroup`
sending the reflection at `i : Ψ` to `weylGroup.ofIdx P i.1`. -/
def subsystemWeylGroupHom : (P.subsystem hΨ hCompl).weylGroup →* P.weylGroup :=
  (Subgroup.inclusion (subsystemWeylSubgroup_le_weylGroup P Ψ)).comp
    (subsystemWeylGroupEquiv P hΨ hCompl).symm.toMonoidHom

/-- The canonical Weyl group homomorphism `RootPairing.subsystemWeylGroupHom` is injective. -/
theorem subsystemWeylGroupHom_injective : Injective (P.subsystemWeylGroupHom hΨ hCompl) :=
  (Subgroup.inclusion_injective (subsystemWeylSubgroup_le_weylGroup P Ψ)).comp
    (MulEquiv.injective _)

/-- `RootPairing.subsystemWeylGroupHom` maps `weylGroup.ofIdx _ i` to `weylGroup.ofIdx P i.1`. -/
@[simp] theorem subsystemWeylGroupHom_ofIdx (i : Ψ) :
    P.subsystemWeylGroupHom hΨ hCompl (weylGroup.ofIdx (P.subsystem hΨ hCompl) i) =
      weylGroup.ofIdx P i.val := by
  have he : subsystemWeylGroupEquiv P hΨ hCompl
      ⟨Equiv.reflection P i.val, Subgroup.subset_closure ⟨i, rfl⟩⟩ =
      weylGroup.ofIdx (P.subsystem hΨ hCompl) i :=
    Subtype.ext (restrictToSubsystemHom_reflection P hΨ hCompl i)
  exact congrArg (Subgroup.inclusion (subsystemWeylSubgroup_le_weylGroup P Ψ))
    ((subsystemWeylGroupEquiv P hΨ hCompl).symm_apply_eq.mpr he.symm)
end FixedSubsystem
end Subsystem
/-! ### Standard Levi subsets and induced Levi bases -/

section LeviSet
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
/-- The Levi root subset generated by `J ⊆ ι`: all root indices `i` with
`P.root i ∈ Submodule.span ℤ (P.root '' J)`. -/
def leviSet (J : Set ι) : Set ι :=
  {i | P.root i ∈ span ℤ (P.root '' J)}

/-- Definitional characterization of `RootPairing.leviSet`. -/
theorem leviSet_def (J : Set ι) : P.leviSet J = {i | P.root i ∈ span ℤ (P.root '' J)} := (rfl)

/-- Membership characterization for `P.leviSet J`. -/
@[simp, grind =] theorem mem_leviSet_iff {J : Set ι} {i : ι} :
    i ∈ P.leviSet J ↔ P.root i ∈ span ℤ (P.root '' J) := (Iff.rfl)

/-- Every index in `J` belongs to `P.leviSet J`. -/
theorem self_mem_leviSet {J : Set ι} {j : ι} (hj : j ∈ J) : j ∈ P.leviSet J :=
  subset_span ⟨j, hj, rfl⟩

/-- For every subset `J ⊆ ι`, `P.leviSet J` is symmetric. -/
theorem isSymmetricSet_leviSet (J : Set ι) : P.IsSymmetricSet (P.leviSet J) := fun i hi ↦ by
  rw [mem_leviSet_iff, P.root_reflectionPerm, P.reflection_apply_self]; exact neg_mem hi

/-- For every subset `J ⊆ ι`, `P.leviSet J` is additively closed. -/
theorem isAddClosed_leviSet (J : Set ι) : P.IsAddClosed (P.leviSet J) := fun _ hi _ hj k hk ↦ by
  rw [mem_leviSet_iff, hk]; exact add_mem hi hj

/-- Whenever `2 ≠ 0` in `R`, the Levi root subset generated by `∅` is empty. -/
@[simp] theorem leviSet_empty [NeZero (2 : R)] : P.leviSet ∅ = ∅ := by
  ext i; simp [P.ne_zero i]

private def leviSupport (J : Finset ι) : Finset (P.leviSet J) :=
  J.attach.map ⟨fun j ↦ ⟨j.val, P.self_mem_leviSet j.property⟩,
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩

private lemma mem_leviSupport_iff {J : Finset ι} {i : P.leviSet J} :
    i ∈ leviSupport P J ↔ i.val ∈ J :=
  ⟨fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨j, -, hj⟩
    exact (congrArg Subtype.val hj) ▸ j.property,
   fun hi ↦ Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_attach _ _, rfl⟩⟩
end LeviSet

namespace Base
private lemma subtype_mem_closure_image {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Ψ : Set ι} {S : Finset Ψ} {J : Set ι} (v : ι → V) (vSub : Ψ → span R (v '' Ψ))
    (hvSub : ∀ k : Ψ, (vSub k : V) = v k.val) (hJS : ∀ j, j ∈ J → ∃ s ∈ S, s.val = j)
    {x : V} (hx : x ∈ AddSubmonoid.closure (v '' J)) (hxΨ : x ∈ span R (v '' Ψ)) :
    (⟨x, hxΨ⟩ : span R (v '' Ψ)) ∈ AddSubmonoid.closure (vSub '' (S : Set Ψ)) := by
  have hsub : AddSubmonoid.closure (v '' J) ≤ (span R (v '' Ψ)).toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr fun _ ⟨j, hjJ, h⟩ ↦ by
      obtain ⟨s, -, hs⟩ := hJS j hjJ; exact h ▸ subset_span ⟨j, hs ▸ s.property, rfl⟩
  refine AddSubmonoid.closure_induction (motive := fun x hx ↦ ∀ hxΨ : x ∈ span R (v '' Ψ),
      (⟨x, hxΨ⟩ : span R (v '' Ψ)) ∈ AddSubmonoid.closure (vSub '' (S : Set Ψ)))
    (by rintro _ ⟨j, hjJ, rfl⟩ _; obtain ⟨s, hsS, hs_eq⟩ := hJS j hjJ
        exact AddSubmonoid.subset_closure
          ⟨s, Finset.mem_coe.mpr hsS, Subtype.ext ((hvSub s).trans (congrArg v hs_eq))⟩)
    (fun _ ↦ zero_mem _)
    (fun _ _ hx₁ hx₂ ih₁ ih₂ _ ↦ add_mem (ih₁ (hsub hx₁)) (ih₂ (hsub hx₂))) hx hxΨ

private lemma mem_of_sum_mem_span_image {ι S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {v : ι → V} {B : Finset ι} (hli : LinearIndepOn S v B) {J : Set ι} (hJ : J ⊆ B)
    {f : ι → S} (hmem : ∑ s ∈ B, f s • v s ∈ span S (v '' J))
    {s : ι} (hsB : s ∈ B) (hfs : f s ≠ 0) : s ∈ J := by
  have himg : v '' J = (fun t : B ↦ v t.val) '' {t : B | t.val ∈ J} := Set.ext fun _ ↦
    ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hJ hj⟩, hj, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t.val, ht, h⟩⟩
  rw [himg, Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨l, hl_supp, hl_eq⟩ := hmem
  have hrhs : ∑ t ∈ B, f t • v t = Finsupp.linearCombination S (fun t : B ↦ v t.val)
      ((Finsupp.linearEquivFunOnFinite S S B).symm fun t ↦ f t.val) := by
    rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Fintype.linearCombination_apply, ← B.sum_coe_sort fun t ↦ f t • v t]
  have hval := congrArg (fun g : B →₀ S ↦ g ⟨s, hsB⟩) (hli (hl_eq.trans hrhs))
  exact Set.mem_ofPred.mp <| hl_supp <| Finsupp.mem_support_iff.mpr
    (by simpa [Finsupp.linearEquivFunOnFinite] using hval.trans_ne hfs)
section LeviGeneral
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
/-- A subset `Ψ ⊆ ι` of root indices is standard Levi with respect to `b : P.Base` if
`Ψ = P.leviSet J` for some subset `J ⊆ b.support` of simple roots. -/
def IsStandardLevi (Ψ : Set ι) : Prop := ∃ J ⊆ (b.support : Set ι), Ψ = P.leviSet J

/-- Characterization of `b.IsStandardLevi Ψ` as `∃ J ⊆ b.support, Ψ = P.leviSet J`. -/
@[simp, grind =] theorem isStandardLevi_iff {Ψ : Set ι} :
    b.IsStandardLevi Ψ ↔ ∃ J ⊆ (b.support : Set ι), Ψ = P.leviSet J := (Iff.rfl)

/-- The Levi root subset generated by the full support `b.support` is `univ`. -/
@[simp] theorem leviSet_support : P.leviSet b.support = univ :=
  eq_univ_iff_forall.mpr fun i ↦ b.root_mem_span_int i
end LeviGeneral
section LeviCharZero
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
private lemma sum_nsmul_mem_closure_of_mem_span {J : Set ι} (hJ : J ⊆ b.support)
    {f : ι → ℕ} {x : M} (hx : x = ∑ s ∈ b.support, f s • P.root s)
    (hmem : x ∈ span ℤ (P.root '' J)) : x ∈ AddSubmonoid.closure (P.root '' J) := by
  have hfZ : ∑ s ∈ b.support, (f s : ℤ) • P.root s ∈ span ℤ (P.root '' J) := by
    rwa [← show x = ∑ s ∈ b.support, (f s : ℤ) • P.root s by simpa using hx]
  rw [hx]; refine sum_mem fun s hsB ↦ ?_; by_cases hfs : f s = 0
  · simp [hfs]
  · exact nsmul_mem (AddSubmonoid.subset_closure (mem_image_of_mem P.root
      (mem_of_sum_mem_span_image (b.linearIndepOn_root.restrict_scalars' ℤ) hJ hfZ hsB
        (Int.natCast_ne_zero.mpr hfs)))) (f s)

/-- In characteristic zero, for `J ⊆ b.support`, `i ∈ P.leviSet J` iff `P.root i` or `-P.root i`
lies in `AddSubmonoid.closure (P.root '' J)`. -/
theorem mem_leviSet_iff_mem_closure_or_neg_mem {J : Set ι} (hJ : J ⊆ b.support) {i : ι} :
    i ∈ P.leviSet J ↔ P.root i ∈ AddSubmonoid.closure (P.root '' J) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' J) := by
  refine ⟨fun hi ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, -, hf_eq | hf_eq⟩ := b.exists_root_eq_sum_nat_or_neg i
    · exact .inl (b.sum_nsmul_mem_closure_of_mem_span hJ hf_eq hi)
    · exact .inr (b.sum_nsmul_mem_closure_of_mem_span hJ (neg_eq_iff_eq_neg.mpr hf_eq) (neg_mem hi))
  · rw [mem_leviSet_iff, ← span_span_of_tower (R := ℕ)]
    simp only [← span_nat_eq_addSubmonoidClosure, mem_toAddSubmonoid] at h
    exact h.elim (fun h' ↦ subset_span h') fun h' ↦ neg_mem_iff.mp (subset_span h')

/-- In characteristic zero, for every subset `J ⊆ b.support`, `P.leviSet J` is reflection-closed. -/
theorem isReflectionClosed_leviSet {J : Set ι} (hJ : J ⊆ b.support) :
    P.IsReflectionClosed (P.leviSet J) := by
  intro i hi k hk; rw [mem_leviSet_iff]
  have hsubR : span ℤ (P.root '' J) ≤ (span R (P.root '' J)).restrictScalars ℤ := by
    rw [← span_span_of_tower (R := ℤ) R (P.root '' J)]; exact subset_span
  have hrefl_R : P.root (P.reflectionPerm i k) ∈ span R (P.root '' J) := by
    rw [P.root_reflectionPerm, P.reflection_apply_root]
    exact Submodule.sub_mem _ (hsubR hk) (Submodule.smul_mem _ _ (hsubR hi))
  obtain ⟨f, -, -, hfr⟩ := b.exists_root_eq_sum_int (P.reflectionPerm i k)
  have hfR : ∑ s ∈ b.support, (f s : R) • P.root s ∈ span R (P.root '' J) := by
    rwa [← hfr.trans (Finset.sum_congr rfl fun s _ ↦ (Int.cast_smul_eq_zsmul R (f s) _).symm)]
  rw [hfr]; refine sum_mem fun s hsB ↦ ?_; by_cases hfs : f s = 0
  · simp [hfs]
  · exact zsmul_mem (subset_span (mem_image_of_mem P.root
      (mem_of_sum_mem_span_image b.linearIndepOn_root hJ hfR hsB (Int.cast_ne_zero.mpr hfs)))) (f s)
end LeviCharZero
section LeviCrystallographic
variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] (b : P.Base)
private lemma coroot_mem_span_int_of_root_mem_span_int {J : Set ι} (hJ : J ⊆ b.support) {i : ι}
    (hi : P.root i ∈ span ℤ (P.root '' J)) : P.coroot i ∈ span ℤ (P.coroot '' J) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hpol_mem : P.RootForm (P.root i) (P.root i) • P.coroot i ∈ span R (P.coroot '' J) := by
    rw [P.rootForm_self_smul_coroot]
    refine Submodule.span_induction (p := fun x _ ↦ 2 • P.Polarization x ∈ _)
      (by rintro _ ⟨j, hj, rfl⟩
          exact P.rootForm_self_smul_coroot j ▸ smul_mem _ _ (subset_span ⟨j, hj, rfl⟩))
      (by simp) (fun _ _ _ _ hy hz ↦ by rw [map_add, nsmul_add]; exact add_mem hy hz)
      (fun c _ _ hy ↦ by rw [LinearMap.map_smul_of_tower, smul_comm]; exact zsmul_mem hy c) hi
  obtain ⟨d, -, -, hdr⟩ := b.flip.exists_root_eq_sum_int i
  change P.coroot i = ∑ s ∈ b.support, d s • P.coroot s at hdr
  have hdR : ∑ s ∈ b.support, (P.RootForm (P.root i) (P.root i) * (d s : R)) • P.coroot s ∈
      span R (P.coroot '' J) := by
    convert hpol_mem using 1; rw [hdr, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul, Int.cast_smul_eq_zsmul]
  rw [hdr]; refine sum_mem fun s hsB ↦ ?_; by_cases hds : d s = 0
  · simp [hds]
  · exact zsmul_mem (subset_span (mem_image_of_mem P.coroot
      (mem_of_sum_mem_span_image b.linearIndepOn_coroot hJ hdR hsB
        (mul_ne_zero (IsAnisotropic.rootForm_root_ne_zero i) (Int.cast_ne_zero.mpr hds))))) (d s)

/-- In a finite crystallographic root pairing over an integral domain of characteristic zero, for
`J ⊆ b.support`, `P.coroot i ∈ span ℤ (P.coroot '' J)` iff `i ∈ P.leviSet J`. -/
theorem coroot_mem_span_int_iff_mem_leviSet {J : Set ι} (hJ : J ⊆ b.support) {i : ι} :
    P.coroot i ∈ span ℤ (P.coroot '' J) ↔ i ∈ P.leviSet J :=
  ⟨fun hi ↦ P.mem_leviSet_iff.mpr (b.flip.coroot_mem_span_int_of_root_mem_span_int hJ hi),
   fun hi ↦ b.coroot_mem_span_int_of_root_mem_span_int hJ (P.mem_leviSet_iff.mp hi)⟩
section LeviBase
variable {J : Finset ι} (hJ : (J : Set ι) ⊆ b.support)
  (hCompl : P.toLinearMap.IsPerfectCompl (P.subrootSpan R (P.leviSet J))
    (P.subcorootSpan R (P.leviSet J)))
/-- Canonical Levi base of `P.subsystem (b.isReflectionClosed_leviSet hJ) hCompl` on `J`. -/
def leviBase : (P.subsystem (b.isReflectionClosed_leviSet hJ) hCompl).Base where
  support := leviSupport P J
  linearIndepOn_root := .of_comp (P.subrootSpan R (P.leviSet J)).subtype <|
    (b.linearIndepOn_root.mono hJ).comp
      (fun x : leviSupport P J ↦ ⟨x.val.val, (mem_leviSupport_iff P).mp x.property⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  linearIndepOn_coroot := .of_comp (P.subcorootSpan R (P.leviSet J)).subtype <|
    (b.linearIndepOn_coroot.mono hJ).comp
      (fun x : leviSupport P J ↦ ⟨x.val.val, (mem_leviSupport_iff P).mp x.property⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  root_mem_or_neg_mem i :=
    let Q := P.subsystem (b.isReflectionClosed_leviSet hJ) hCompl
    have hJS : ∀ j, j ∈ (J : Set ι) → ∃ s ∈ leviSupport P J, s.val = j := fun j hj ↦
      ⟨⟨j, P.self_mem_leviSet hj⟩, (mem_leviSupport_iff P).mpr hj, rfl⟩
    ((b.mem_leviSet_iff_mem_closure_or_neg_mem hJ).mp i.property).imp
      (fun h ↦ subtype_mem_closure_image P.root Q.root (fun _ ↦ rfl) hJS h (Q.root i).property)
      (fun h ↦ subtype_mem_closure_image P.root Q.root (fun _ ↦ rfl) hJS h (-Q.root i).property)
  coroot_mem_or_neg_mem i :=
    let Q := P.subsystem (b.isReflectionClosed_leviSet hJ) hCompl
    have hJS : ∀ j, j ∈ (J : Set ι) → ∃ s ∈ leviSupport P J, s.val = j := fun j hj ↦
      ⟨⟨j, P.self_mem_leviSet hj⟩, (mem_leviSupport_iff P).mpr hj, rfl⟩
    have hi_cor : i.val ∈ P.flip.leviSet J :=
      P.flip.mem_leviSet_iff.mpr ((b.coroot_mem_span_int_iff_mem_leviSet hJ).mpr i.property)
    ((b.flip.mem_leviSet_iff_mem_closure_or_neg_mem hJ).mp hi_cor).imp
      (fun h ↦ subtype_mem_closure_image P.coroot Q.coroot (fun _ ↦
        rfl) hJS h (Q.coroot i).property)
      (fun h ↦ subtype_mem_closure_image P.coroot Q.coroot (fun _ ↦
        rfl) hJS h (-Q.coroot i).property)

/-- Support membership characterization for `RootPairing.Base.leviBase`. -/
@[simp] theorem mem_support_leviBase_iff {i : P.leviSet J} :
    i ∈ (b.leviBase hJ hCompl).support ↔ i.val ∈ J := mem_leviSupport_iff P

/-- The `S`-valued Cartan matrix of `b.leviBase hJ hCompl` agrees entrywise with the principal
`J × J` submatrix of `b.cartanMatrixIn S`. -/
@[simp] theorem leviBase_cartanMatrixIn_apply {S : Type*} [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [P.IsValuedIn S] (i j : (b.leviBase hJ hCompl).support) :
    (b.leviBase hJ hCompl).cartanMatrixIn S i j =
      b.cartanMatrixIn S ⟨i.val.val, hJ ((b.mem_support_leviBase_iff hJ hCompl).mp i.property)⟩
        ⟨j.val.val, hJ ((b.mem_support_leviBase_iff hJ hCompl).mp j.property)⟩ :=
  P.subsystem_pairingIn (b.isReflectionClosed_leviSet hJ) hCompl S i.val j.val

/-- The integer Cartan matrix of `b.leviBase hJ hCompl` agrees entrywise with the principal
`J × J` submatrix of `b.cartanMatrix`. -/
theorem leviBase_cartanMatrix_apply (i j : (b.leviBase hJ hCompl).support) :
    (b.leviBase hJ hCompl).cartanMatrix i j =
      b.cartanMatrix ⟨i.val.val, hJ ((b.mem_support_leviBase_iff hJ hCompl).mp i.property)⟩
        ⟨j.val.val, hJ ((b.mem_support_leviBase_iff hJ hCompl).mp j.property)⟩ :=
  b.leviBase_cartanMatrixIn_apply hJ hCompl i j
end LeviBase
end LeviCrystallographic
end Base
end RootPairing

namespace TauCeti.DynkinType
/-- Nontriviality of the root index set `Fin 6` of the rational root system of type `A₂`. -/
scoped instance instNontrivialFinNumRootsATwo : Nontrivial (Fin (A 2).numRoots) :=
  Fin.nontrivial_iff_two_le.mpr (by decide)
end TauCeti.DynkinType

namespace RootPairing
/-! ### Type `A₂` separation and non-vacuity witnesses -/
section Witnesses
open TauCeti
open scoped TauCeti.DynkinType
/-- The antipodal highest-root pair `{θ, -θ}` in the rational root system of type `A₂`. -/
def a2HighestRootPair : Set (Fin (DynkinType.A 2).numRoots) :=
  let P := (DynkinType.A 2).rationalRootSystem (by decide)
  let b := (DynkinType.A 2).rationalBase (by decide)
  {b.highestRoot, P.reflectionPerm b.highestRoot b.highestRoot}

/-- Definitional characterization of `RootPairing.a2HighestRootPair`. -/
theorem a2HighestRootPair_def : a2HighestRootPair =
    {((DynkinType.A 2).rationalBase (by decide)).highestRoot,
     ((DynkinType.A 2).rationalRootSystem (by decide)).reflectionPerm
       ((DynkinType.A 2).rationalBase (by decide)).highestRoot
       ((DynkinType.A 2).rationalBase (by decide)).highestRoot} := (rfl)

/-- The highest-root pair `{θ, -θ}` in type `A₂` is nonempty. -/
theorem a2HighestRootPair_nonempty : a2HighestRootPair.Nonempty := ⟨_, mem_insert _ _⟩

/-- The highest-root pair `{θ, -θ}` in type `A₂` is symmetric. -/
theorem isSymmetricSet_a2HighestRootPair :
    ((DynkinType.A 2).rationalRootSystem (by decide)).IsSymmetricSet a2HighestRootPair := by
  let P := (DynkinType.A 2).rationalRootSystem (by decide)
  let θ := ((DynkinType.A 2).rationalBase (by decide)).highestRoot
  rintro i (rfl | rfl)
  · exact mem_insert_of_mem _ rfl
  · refine Or.inl (P.root.injective ?_)
    have h1 := P.root_reflectionPerm (P.reflectionPerm θ θ) (P.reflectionPerm θ θ)
    rw [h1, P.reflection_apply_self, P.root_reflectionPerm, P.reflection_apply_self, neg_neg]

/-- The highest-root pair `{θ, -θ}` in type `A₂` is additively closed. -/
theorem isAddClosed_a2HighestRootPair :
    ((DynkinType.A 2).rationalRootSystem (by decide)).IsAddClosed a2HighestRootPair := by
  let P := (DynkinType.A 2).rationalRootSystem (by decide)
  let θ := ((DynkinType.A 2).rationalBase (by decide)).highestRoot
  rintro i (rfl | rfl) j (rfl | rfl) k hk
  · exact (P.nsmul_notMem_range_root ⟨k, hk.trans (two_nsmul (P.root θ)).symm⟩).elim
  · exact (P.ne_zero k
      (by rw [hk, P.root_reflectionPerm, P.reflection_apply_self, add_neg_cancel])).elim
  · exact (P.ne_zero k
      (by rw [hk, P.root_reflectionPerm, P.reflection_apply_self, neg_add_cancel])).elim
  · exact (P.nsmul_notMem_range_root
      ⟨k, hk.trans (two_nsmul (P.root (P.reflectionPerm θ θ))).symm⟩).elim

/-- The highest-root pair `{θ, -θ}` in type `A₂` is reflection-closed. -/
theorem isReflectionClosed_a2HighestRootPair :
    ((DynkinType.A 2).rationalRootSystem (by decide)).IsReflectionClosed a2HighestRootPair :=
  isAddClosed_a2HighestRootPair.isReflectionClosed isSymmetricSet_a2HighestRootPair

private lemma exists_a2_sum_simple_roots (ht : (DynkinType.A 2).Valid) :
    ∃ γ : Fin (DynkinType.A 2).numRoots,
      ((DynkinType.A 2).rationalRootSystem ht).root γ =
        ((DynkinType.A 2).rationalRootSystem ht).root
          ((DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩) +
        ((DynkinType.A 2).rationalRootSystem ht).root
          ((DynkinType.A 2).simpleIndex ht ⟨1, by decide⟩) ∧
      ((DynkinType.A 2).rationalBase ht).height γ = 2 := by
  let i₀ : Fin (DynkinType.A 2).rank := ⟨0, by decide⟩
  let i₁ : Fin (DynkinType.A 2).rank := ⟨1, by decide⟩
  have hne : (DynkinType.A 2).simpleSupportEquiv ht i₀ ≠
      (DynkinType.A 2).simpleSupportEquiv ht i₁ := fun h ↦
    absurd (congrArg Fin.val (((DynkinType.A 2).simpleSupportEquiv ht).injective h)) (by decide)
  have hcartan : ((DynkinType.A 2).rationalBase ht).cartanMatrix
      ((DynkinType.A 2).simpleSupportEquiv ht i₀)
      ((DynkinType.A 2).simpleSupportEquiv ht i₁) ≠ 0 := by
    have hM : (DynkinType.A 2).cartanMatrix = CartanMatrix.A 2 := DynkinType.cartanMatrix_A 2
    rw [(DynkinType.A 2).cartanMatrix_rationalBase ht i₀ i₁,
      (congrFun (congrFun hM i₀) i₁).trans
        (by decide : CartanMatrix.A 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = -1)]
    omega
  obtain ⟨γ, hγ⟩ := not_not.mp <|
    (((DynkinType.A 2).rationalBase ht).cartanMatrix_apply_eq_zero_iff hne).not.mp hcartan
  have hγ' := hγ.trans (congrArg₂ (· + ·)
    (congrArg ((DynkinType.A 2).rationalRootSystem ht).root
      (DynkinType.coe_simpleSupportEquiv (DynkinType.A 2) ht i₀))
    (congrArg ((DynkinType.A 2).rationalRootSystem ht).root
      (DynkinType.coe_simpleSupportEquiv (DynkinType.A 2) ht i₁)))
  refine ⟨γ, hγ', ?_⟩
  rw [Base.height_add _ hγ', Base.height_one_of_mem_support (DynkinType.simpleIndex_mem_support i₀),
    Base.height_one_of_mem_support (DynkinType.simpleIndex_mem_support i₁)]; norm_num

/-- **Separation of closed and standard Levi subsystems**: in the type `A₂` rational root system,
`{θ, -θ}` is reflection-closed and additively closed but not standard Levi. -/
theorem not_isStandardLevi_a2HighestRootPair :
    ¬ ((DynkinType.A 2).rationalBase (by decide)).IsStandardLevi a2HighestRootPair := by
  let ht : (DynkinType.A 2).Valid := by decide
  let b := (DynkinType.A 2).rationalBase ht; let P := (DynkinType.A 2).rationalRootSystem ht
  rintro ⟨J, hJ, hΨ⟩; obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hfZ : ∑ s ∈ b.support, (f s : ℤ) • P.root s ∈ span ℤ (P.root '' J) := by
    rw [← show P.root b.highestRoot = ∑ s ∈ b.support, (f s : ℤ) • P.root s by
      simpa only [natCast_zsmul] using hf_eq]
    exact P.mem_leviSet_iff.mp (hΨ ▸ mem_insert b.highestRoot _)
  have hsupp : (b.support : Set _) ⊆ J := fun s hs ↦
    Base.mem_of_sum_mem_span_image (b.linearIndepOn_root.restrict_scalars' ℤ) hJ hfZ hs
      (Int.natCast_ne_zero.mpr (hf_pos s hs).ne')
  rw [Subset.antisymm hJ hsupp, b.leviSet_support] at hΨ
  let α₁ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  obtain ⟨γ, -, hht_γ⟩ := exists_a2_sum_simple_roots ht
  have hht_θ : 2 ≤ b.height b.highestRoot := hht_γ ▸ b.height_le_height_highestRoot γ
  have hht_α₁ : b.height α₁ = 1 :=
    Base.height_one_of_mem_support (DynkinType.simpleIndex_mem_support _)
  have hα₁_mem : α₁ ∈ ({b.highestRoot, P.reflectionPerm b.highestRoot b.highestRoot} : Set _) := by
    rw [← a2HighestRootPair_def, hΨ]; exact mem_univ α₁
  rcases hα₁_mem with h1 | h2
  · rw [h1] at hht_α₁; omega
  · have hht_neg := b.height_reflectionPerm_self b.highestRoot
    change b.height (P.reflectionPerm b.highestRoot b.highestRoot) = -b.height b.highestRoot
      at hht_neg
    rw [mem_singleton_iff.mp h2, hht_neg] at hht_α₁; omega

/-- Positive witness for `RootPairing.Base.IsStandardLevi` on the type `A₂` rational root system. -/
theorem isStandardLevi_univ_a2 : ((DynkinType.A 2).rationalBase (by decide)).IsStandardLevi univ :=
  ⟨((DynkinType.A 2).rationalBase (by decide)).support, Subset.rfl,
    ((DynkinType.A 2).rationalBase (by decide)).leviSet_support.symm⟩

/-- Negative witness for `RootPairing.IsSymmetricSet` on type `A₂`: `{α₁}` is not symmetric. -/
theorem not_isSymmetricSet_a2SimpleSingleton :
    ¬ ((DynkinType.A 2).rationalRootSystem (by decide)).IsSymmetricSet
      {(DynkinType.A 2).simpleIndex (by decide) ⟨0, by decide⟩} := fun hSymm ↦ by
  let P := (DynkinType.A 2).rationalRootSystem (by decide)
  let α₁ := (DynkinType.A 2).simpleIndex (by decide) ⟨0, by decide⟩
  have heq : P.reflectionPerm α₁ α₁ = α₁ := mem_singleton_iff.mp (hSymm (mem_singleton α₁))
  have h := congrArg (fun j ↦ P.pairing j α₁) heq
  rw [P.pairing_reflectionPerm_self_left, P.pairing_same] at h; norm_num at h

/-- Negative witness for `RootPairing.IsReflectionClosed` on type `A₂`: `{α₁}` is not closed. -/
theorem not_isReflectionClosed_a2SimpleSingleton :
    ¬ ((DynkinType.A 2).rationalRootSystem (by decide)).IsReflectionClosed
      {(DynkinType.A 2).simpleIndex (by decide) ⟨0, by decide⟩} :=
  fun h ↦ not_isSymmetricSet_a2SimpleSingleton h.isSymmetricSet

/-- Negative witness for `RootPairing.IsAddClosed` on type `A₂`: `{α₁, α₂}` is not add-closed. -/
theorem not_isAddClosed_a2SimplePair :
    ¬ ((DynkinType.A 2).rationalRootSystem (by decide)).IsAddClosed
      {(DynkinType.A 2).simpleIndex (by decide) ⟨0, by decide⟩,
       (DynkinType.A 2).simpleIndex (by decide) ⟨1, by decide⟩} := by
  let ht : (DynkinType.A 2).Valid := by decide
  obtain ⟨γ, hγ, hht_γ⟩ := exists_a2_sum_simple_roots ht; intro hAdd
  rcases hAdd (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)) hγ with h1 | h2
  · rw [h1, Base.height_one_of_mem_support (DynkinType.simpleIndex_mem_support _)] at hht_γ; omega
  · rw [mem_singleton_iff.mp h2,
      Base.height_one_of_mem_support (DynkinType.simpleIndex_mem_support _)] at hht_γ; omega
end Witnesses
end RootPairing
