module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.GroupTheory.Finiteness

/-!
# Two-Sided Ideals, Rees Quotients, Nilpotent Semigroups, and Bands

Two-sided ideals, Rees congruences and quotients, decomposability, set and subsemigroup powers,
null and $k$-nilpotent semigroups, ideal extensions by null semigroups, and bands.

## Main declarations

- `Semigroup.IsTwoSidedIdeal`, `Semigroup.twoSidedPrincipalIdeal`, `Semigroup.leftPrincipalIdeal`,
  `Semigroup.rightPrincipalIdeal`, `Semigroup.isSimple_iff_forall_isTwoSidedIdeal_eq_univ`.
- `Semigroup.reesCon`, `Semigroup.ReesQuotient`, `Semigroup.reesMk`, `Semigroup.reesZero`,
  `Semigroup.reesLift`, `Semigroup.reesLiftEquiv`, `Semigroup.reesLiftZeroEquiv`,
  `Semigroup.nat_card_reesQuotient_eq_compl_add_one`,
  `Semigroup.nat_card_reesQuotient_add_nat_card`.
- `Semigroup.IsDecomposable`, `Semigroup.IsIndecomposable`, `Semigroup.setMulPow`,
  `Semigroup.subsemigroupPow`, `Semigroup.isMulFG_subsemigroupPow`.
- `Semigroup.IsZeroElem`, `Semigroup.IsNullSemigroup`, `Semigroup.IsNilpotentOfClass`,
  `Semigroup.IsNilpotentSemigroup`, `Semigroup.IsIdealExtensionByNull`,
  `Semigroup.isNullSemigroup_iff_isNilpotentOfClass_two`,
  `Semigroup.IsNilpotentSemigroup.finite_of_isMulFG`,
  `Semigroup.isNilpotentOfClass_finMonogenic_one`.
- `Semigroup.IsBand`, `Semigroup.IsLeftZeroSemigroup`, `Semigroup.IsRightZeroSemigroup`,
  `Semigroup.IsRectangularBand`, `Semigroup.LeftZeroSemigroup`, `Semigroup.RightZeroSemigroup`,
  `Semigroup.isRectangularBand_iff_isBand_and_mul_middle`,
  `Semigroup.IsBand.comm_iff_hasUniqueInverses`, `Semigroup.IsRectangularBand.mulEquivProd`.

## References

* Jorge Almeida, Ondřej Klíma, *Binary patterns in the Prouhet-Thue-Morse sequence*,
  arXiv:1904.07137 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Two-Sided Ideals and Principal Ideals -/

section TwoSidedIdeals
variable {S : Type*} [Semigroup S]
/-- A subset $I \subseteq S$ is a *two-sided ideal* if $s x, x s \in I$ for $x \in I, s \in S$. -/
def IsTwoSidedIdeal (I : Set S) : Prop := (∀ s x, x ∈ I → s * x ∈ I) ∧ (∀ x s, x ∈ I → x * s ∈ I)

lemma isTwoSidedIdeal_def (I : Set S) :
    IsTwoSidedIdeal I = ((∀ s x, x ∈ I → s * x ∈ I) ∧ (∀ x s, x ∈ I → x * s ∈ I)) := rfl

@[simp, grind =] theorem isTwoSidedIdeal_iff {I : Set S} :
    IsTwoSidedIdeal I ↔ (∀ s x, x ∈ I → s * x ∈ I) ∧ (∀ x s, x ∈ I → x * s ∈ I) := Iff.rfl

theorem IsTwoSidedIdeal.mul_left {I : Set S} (h : IsTwoSidedIdeal I) (s : S) {x : S} (hx : x ∈ I) :
    s * x ∈ I := h.1 s x hx

theorem IsTwoSidedIdeal.mul_right {I : Set S} (h : IsTwoSidedIdeal I) {x : S} (hx : x ∈ I) (s : S) :
    x * s ∈ I := h.2 x s hx

theorem isTwoSidedIdeal_empty : IsTwoSidedIdeal (∅ : Set S) :=
  ⟨fun _ _ ↦ False.elim, fun _ _ ↦ False.elim⟩

theorem isTwoSidedIdeal_univ : IsTwoSidedIdeal (Set.univ : Set S) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

theorem IsTwoSidedIdeal.inter {I J : Set S} (hI : IsTwoSidedIdeal I) (hJ : IsTwoSidedIdeal J) :
    IsTwoSidedIdeal (I ∩ J) :=
  ⟨fun s _ ⟨a, b⟩ ↦ ⟨hI.1 s _ a, hJ.1 s _ b⟩, fun _ s ⟨a, b⟩ ↦ ⟨hI.2 _ s a, hJ.2 _ s b⟩⟩

theorem IsTwoSidedIdeal.union {I J : Set S} (hI : IsTwoSidedIdeal I) (hJ : IsTwoSidedIdeal J) :
    IsTwoSidedIdeal (I ∪ J) :=
  ⟨fun s _ h ↦ h.imp (hI.1 s _) (hJ.1 s _), fun _ s h ↦ h.imp (hI.2 _ s) (hJ.2 _ s)⟩

theorem isTwoSidedIdeal_sInter {𝒞 : Set (Set S)} (h : ∀ I ∈ 𝒞, IsTwoSidedIdeal I) :
    IsTwoSidedIdeal (⋂₀ 𝒞) :=
  ⟨fun s _ hx I hI ↦ (h I hI).1 s _ (hx I hI), fun _ s hx I hI ↦ (h I hI).2 _ s (hx I hI)⟩

theorem isTwoSidedIdeal_sUnion {𝒞 : Set (Set S)} (h : ∀ I ∈ 𝒞, IsTwoSidedIdeal I) :
    IsTwoSidedIdeal (⋃₀ 𝒞) :=
  ⟨fun s _ ⟨I, hI, x⟩ ↦ ⟨I, hI, (h I hI).1 s _ x⟩, fun _ s ⟨I, hI, x⟩ ↦ ⟨I, hI, (h I hI).2 _ s x⟩⟩

theorem IsTwoSidedIdeal.preimage {T : Type*} [Semigroup T] {J : Set T} (hJ : IsTwoSidedIdeal J)
    (f : S →ₙ* T) : IsTwoSidedIdeal (f ⁻¹' J) :=
  ⟨fun s _ hx ↦ by change f (s * _) ∈ J; rw [map_mul]; exact hJ.1 (f s) _ hx,
   fun _ s hx ↦ by change f (_ * s) ∈ J; rw [map_mul]; exact hJ.2 _ (f s) hx⟩

/-- The principal two-sided ideal $J(a) = \{b \in S \mid b \le_{\mathcal{J}} a\}$. -/
def twoSidedPrincipalIdeal (a : S) : Set S := {b | GreenJLE b a}

lemma twoSidedPrincipalIdeal_def (a : S) : twoSidedPrincipalIdeal a = {b | GreenJLE b a} := rfl

@[simp, grind =] theorem mem_twoSidedPrincipalIdeal_iff {a b : S} :
    b ∈ twoSidedPrincipalIdeal a ↔ GreenJLE b a := Iff.rfl

/-- The principal left ideal $L(a) = \{b \in S \mid b \le_{\mathcal{L}} a\}$. -/
def leftPrincipalIdeal (a : S) : Set S := {b | GreenLLE b a}

lemma leftPrincipalIdeal_def (a : S) : leftPrincipalIdeal a = {b | GreenLLE b a} := rfl

@[simp, grind =] theorem mem_leftPrincipalIdeal_iff {a b : S} :
    b ∈ leftPrincipalIdeal a ↔ GreenLLE b a := Iff.rfl

/-- The principal right ideal $R(a) = \{b \in S \mid b \le_{\mathcal{R}} a\}$. -/
def rightPrincipalIdeal (a : S) : Set S := {b | GreenRLE b a}

lemma rightPrincipalIdeal_def (a : S) : rightPrincipalIdeal a = {b | GreenRLE b a} := rfl

@[simp, grind =] theorem mem_rightPrincipalIdeal_iff {a b : S} :
    b ∈ rightPrincipalIdeal a ↔ GreenRLE b a := Iff.rfl

/-- Every principal ideal `twoSidedPrincipalIdeal a` is a two-sided ideal of $S$. -/
theorem isTwoSidedIdeal_twoSidedPrincipalIdeal (a : S) :
    IsTwoSidedIdeal (twoSidedPrincipalIdeal a) :=
  ⟨fun s _ hx ↦ (greenJLE_mul_left s _).trans hx, fun _ s hx ↦ (greenJLE_mul_right _ s).trans hx⟩

/-- `twoSidedPrincipalIdeal a` is the smallest two-sided ideal containing `a`. -/
theorem IsTwoSidedIdeal.twoSidedPrincipalIdeal_subset {I : Set S} (hI : IsTwoSidedIdeal I)
    {a : S} (ha : a ∈ I) : twoSidedPrincipalIdeal a ⊆ I := by
  rintro b ⟨u, v, huv⟩; cases u <;> cases v <;>
    simp only [one_mul, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv <;> subst huv
  · exact ha
  · exact hI.2 _ _ ha
  · exact hI.1 _ _ ha
  · exact hI.2 _ _ (hI.1 _ _ ha)

omit [Semigroup S] in
private lemma ideal_eq_iff_le {r : S → S → Prop} (hr : ∀ x, r x x)
    (ht : ∀ {x y z}, r x y → r y z → r x z) {a b : S} :
    (r a b ∧ r b a) ↔ ({c | r c a} : Set S) = {c | r c b} :=
  ⟨fun ⟨hab, hba⟩ ↦ Set.Subset.antisymm (fun _ h ↦ ht h hab) fun _ h ↦ ht h hba,
   fun h ↦ ⟨(Set.ext_iff.mp h a).mp (hr a), (Set.ext_iff.mp h b).mpr (hr b)⟩⟩

/-- Green's $\le_{\mathcal{J}}$ order coincides with inclusion of principal two-sided ideals. -/
theorem greenJLE_iff_twoSidedPrincipalIdeal_subset {a b : S} :
    GreenJLE b a ↔ twoSidedPrincipalIdeal b ⊆ twoSidedPrincipalIdeal a :=
  ⟨fun hba _ hcb ↦ hcb.trans hba, fun h ↦ h (GreenJLE.refl b)⟩

theorem greenJ_iff_twoSidedPrincipalIdeal_eq {a b : S} :
    GreenJ a b ↔ twoSidedPrincipalIdeal a = twoSidedPrincipalIdeal b :=
  ideal_eq_iff_le GreenJLE.refl GreenJLE.trans

theorem greenLLE_iff_leftPrincipalIdeal_subset {a b : S} :
    GreenLLE b a ↔ leftPrincipalIdeal b ⊆ leftPrincipalIdeal a :=
  ⟨fun hba _ hcb ↦ hcb.trans hba, fun h ↦ h (GreenLLE.refl b)⟩

theorem greenL_iff_leftPrincipalIdeal_eq {a b : S} :
    GreenL a b ↔ leftPrincipalIdeal a = leftPrincipalIdeal b :=
  ideal_eq_iff_le GreenLLE.refl GreenLLE.trans

theorem greenRLE_iff_rightPrincipalIdeal_subset {a b : S} :
    GreenRLE b a ↔ rightPrincipalIdeal b ⊆ rightPrincipalIdeal a :=
  ⟨fun hba _ hcb ↦ hcb.trans hba, fun h ↦ h (GreenRLE.refl b)⟩

theorem greenR_iff_rightPrincipalIdeal_eq {a b : S} :
    GreenR a b ↔ rightPrincipalIdeal a = rightPrincipalIdeal b :=
  ideal_eq_iff_le GreenRLE.refl GreenRLE.trans

/-- A semigroup $S$ is simple iff every principal two-sided ideal equals `Set.univ`. -/
theorem isSimple_iff_forall_twoSidedPrincipalIdeal_eq_univ :
    IsSimple S ↔ ∀ a : S, twoSidedPrincipalIdeal a = Set.univ :=
  ⟨fun h a ↦ Set.eq_univ_iff_forall.mpr fun b ↦ (h b a).1,
   fun h a b ↦ ⟨Set.eq_univ_iff_forall.mp (h b) a, Set.eq_univ_iff_forall.mp (h a) b⟩⟩

/-- A semigroup $S$ is simple iff every nonempty two-sided ideal equals `Set.univ`. -/
theorem isSimple_iff_forall_isTwoSidedIdeal_eq_univ :
    IsSimple S ↔ ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I = Set.univ :=
  isSimple_iff_forall_twoSidedPrincipalIdeal_eq_univ.trans
    ⟨fun h _ hI ⟨a, ha⟩ ↦ Set.eq_univ_of_univ_subset ((h a) ▸ hI.twoSidedPrincipalIdeal_subset ha),
     fun h a ↦ h _ (isTwoSidedIdeal_twoSidedPrincipalIdeal a) ⟨a, GreenJLE.refl a⟩⟩
end TwoSidedIdeals

/-! ### 2. Rees Congruence and Rees Quotient Semigroup -/

section ReesQuotient
/-- The *Rees congruence* $\equiv_I$ collapsing a two-sided ideal $I \subseteq S$. -/
def reesCon {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) : Con S where
  r x y := x = y ∨ (x ∈ I ∧ y ∈ I)
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩,
    fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _⟩ ↦
      h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩
  mul' h₁ h₂ := h₁.elim (fun e ↦ e ▸ h₂.elim (fun e' ↦ Or.inl (congrArg _ e'))
    fun ⟨a, b⟩ ↦ Or.inr ⟨hI.1 _ _ a, hI.1 _ _ b⟩) fun ⟨a, b⟩ ↦ Or.inr ⟨hI.2 _ _ a, hI.2 _ _ b⟩

lemma reesCon_def {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) (x y : S) :
    reesCon hI x y = (x = y ∨ (x ∈ I ∧ y ∈ I)) := rfl

@[simp, grind =] theorem reesCon_iff {S : Type*} [Semigroup S] {I : Set S}
    {hI : IsTwoSidedIdeal I} {x y : S} : reesCon hI x y ↔ x = y ∨ (x ∈ I ∧ y ∈ I) := Iff.rfl

/-- The *Rees quotient semigroup* $S / I$ collapsing a two-sided ideal $I \subseteq S$. -/
def ReesQuotient {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) : Type _ :=
  (reesCon hI).Quotient

lemma ReesQuotient.def_eq {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) :
    ReesQuotient hI = (reesCon hI).Quotient := rfl

/-- Semigroup structure on `ReesQuotient hI`. -/
instance instSemigroupReesQuotient {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) : Semigroup (ReesQuotient hI) :=
  inferInstanceAs (Semigroup (reesCon hI).Quotient)

/-- Canonical quotient homomorphism $\pi_I : S \to_{\mathrm{n}*} S / I$. -/
def reesMk {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) :
    S →ₙ* ReesQuotient hI := (reesCon hI).mkMulHom

lemma reesMk_def {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) :
    reesMk hI = (reesCon hI).mkMulHom := rfl

/-- Induction principle for `ReesQuotient hI` via `reesMk hI`. -/
@[elab_as_elim, induction_eliminator]
protected theorem ReesQuotient.inductionOn {S : Type*} [Semigroup S] {I : Set S}
    {hI : IsTwoSidedIdeal I} {C : ReesQuotient hI → Prop} (q : ReesQuotient hI)
    (h : ∀ x : S, C (reesMk hI x)) : C q := Quotient.ind h q

/-- The Rees quotient homomorphism `Semigroup.reesMk hI` is surjective. -/
theorem reesMk_surjective {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) :
    Function.Surjective (reesMk hI) := Quotient.mk''_surjective

section ReesAPI
variable {S : Type*} [Semigroup S] {I : Set S} {hI : IsTwoSidedIdeal I}
@[simp, grind =] theorem reesMk_eq_iff {x y : S} :
    reesMk hI x = reesMk hI y ↔ x = y ∨ (x ∈ I ∧ y ∈ I) := (reesCon hI).eq.trans reesCon_iff

theorem reesMk_eq_of_mem {x y : S} (hx : x ∈ I) (hy : y ∈ I) : reesMk hI x = reesMk hI y :=
  reesMk_eq_iff.mpr (Or.inr ⟨hx, hy⟩)

/-- For $x \notin I$, `reesMk hI x = reesMk hI y` holds if and only if $x = y$. -/
theorem reesMk_eq_iff_of_notMem {x y : S} (hx : x ∉ I) : reesMk hI x = reesMk hI y ↔ x = y :=
  ⟨fun h ↦ (reesMk_eq_iff.mp h).elim id fun hxy ↦ (hx hxy.1).elim, fun h ↦ h ▸ rfl⟩

/-- The Rees quotient map `reesMk hI` is injective on the complement $I^c$. -/
theorem reesMk_injOn_compl (hI : IsTwoSidedIdeal I) : Set.InjOn (reesMk hI) Iᶜ :=
  fun _ hx _ _ hxy ↦ (reesMk_eq_iff_of_notMem hx).mp hxy

/-- For $x \notin I$, the congruence class of $x$ is the singleton $\{x\}$. -/
theorem reesClass_eq_singleton_of_notMem {x : S} (hx : x ∉ I) :
    reesMk hI ⁻¹' {reesMk hI x} = {x} := Set.ext fun _ ↦
  ⟨fun h ↦ ((reesMk_eq_iff_of_notMem hx).mp h.symm).symm, fun h ↦ h ▸ rfl⟩

/-- The collapsed zero element $0_I \in S / I$ when $I$ is nonempty. -/
noncomputable def reesZero (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) : ReesQuotient hI :=
  reesMk hI hne.some

lemma reesZero_def (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) :
    reesZero hI hne = reesMk hI hne.some := rfl

theorem reesMk_eq_reesZero_of_mem (hne : I.Nonempty) {x : S} (hx : x ∈ I) :
    reesMk hI x = reesZero hI hne := reesMk_eq_of_mem hx hne.some_mem

@[simp, grind =] theorem reesZero_mul (hne : I.Nonempty) (q : ReesQuotient hI) :
    reesZero hI hne * q = reesZero hI hne := q.inductionOn fun y ↦
  (map_mul (reesMk hI) _ y).symm.trans (reesMk_eq_reesZero_of_mem hne (hI.2 _ y hne.some_mem))

@[simp, grind =] theorem mul_reesZero (hne : I.Nonempty) (q : ReesQuotient hI) :
    q * reesZero hI hne = reesZero hI hne := q.inductionOn fun x ↦
  (map_mul (reesMk hI) x _).symm.trans (reesMk_eq_reesZero_of_mem hne (hI.1 x _ hne.some_mem))

@[simp, grind =] theorem reesMk_eq_reesZero_iff (hne : I.Nonempty) {x : S} :
    reesMk hI x = reesZero hI hne ↔ x ∈ I :=
  ⟨fun h ↦ (reesMk_eq_iff.mp h).elim (fun e ↦ e ▸ hne.some_mem) And.left,
    reesMk_eq_reesZero_of_mem hne⟩

/-- The fiber of `reesMk hI` over `reesZero hI hne` is precisely $I$. -/
theorem reesMk_preimage_singleton_reesZero (hne : I.Nonempty) :
    reesMk hI ⁻¹' {reesZero hI hne} = I := Set.ext fun _ ↦ reesMk_eq_reesZero_iff hne
end ReesAPI

section ReesUniversalAndCardinality
variable {S T : Type*} [Semigroup S] [Semigroup T] {I : Set S} (hI : IsTwoSidedIdeal I)
/-- Universal lift of a homomorphism $f : S \to_{\mathrm{n}*} T$ constant on $I$. -/
def reesLift (f : S →ₙ* T) (hf : ∀ x ∈ I, ∀ y ∈ I, f x = f y) : ReesQuotient hI →ₙ* T :=
  ⟨fun q ↦ Con.liftOn q f fun _ _ hab ↦
    (reesCon_iff.mp hab).elim (fun e ↦ e ▸ rfl) fun ⟨a, b⟩ ↦ hf _ a _ b,
   fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ map_mul f x y⟩

@[simp, grind =] theorem reesLift_reesMk (f : S →ₙ* T) (hf : ∀ x ∈ I, ∀ y ∈ I, f x = f y)
    (x : S) : reesLift hI f hf (reesMk hI x) = f x := rfl

@[simp] theorem reesLift_comp_reesMk (f : S →ₙ* T) (hf : ∀ x ∈ I, ∀ y ∈ I, f x = f y) :
    (reesLift hI f hf).comp (reesMk hI) = f := by ext; rfl

/-- Uniqueness of the universal factorization through `Semigroup.reesLift`. -/
theorem reesLift_unique (f : S →ₙ* T) (hf : ∀ x ∈ I, ∀ y ∈ I, f x = f y)
    (g : ReesQuotient hI →ₙ* T) (hg : g.comp (reesMk hI) = f) : g = reesLift hI f hf := by
  ext q; exact q.inductionOn fun x ↦ DFunLike.congr_fun hg x

/-- Universal bijection between homomorphisms out of `ReesQuotient hI` and homomorphisms out of
$S$ constant on $I$. -/
def reesLiftEquiv : (ReesQuotient hI →ₙ* T) ≃ {f : S →ₙ* T // ∀ x ∈ I, ∀ y ∈ I, f x = f y} :=
  ⟨fun g ↦ ⟨g.comp (reesMk hI), fun _ hx _ hy ↦ congrArg g (reesMk_eq_of_mem hx hy)⟩,
   fun f ↦ reesLift hI f.val f.property, fun g ↦ (reesLift_unique hI _ _ g rfl).symm,
   fun f ↦ Subtype.ext (reesLift_comp_reesMk hI f.val f.property)⟩

@[simp, grind =] theorem coe_reesLiftEquiv_apply (g : ReesQuotient hI →ₙ* T) (x : S) :
    ((reesLiftEquiv hI g : S →ₙ* T) x) = g (reesMk hI x) := rfl

@[simp, grind =] theorem reesLiftEquiv_symm_apply
    (f : {f : S →ₙ* T // ∀ x ∈ I, ∀ y ∈ I, f x = f y}) :
    (reesLiftEquiv hI).symm f = reesLift hI f.val f.property := rfl

/-- For nonempty $I$, homomorphisms $S / I \to T$ sending $0_I \mapsto z$ correspond bijectively
to homomorphisms $S \to T$ constant with value $z$ on $I$. -/
def reesLiftZeroEquiv (hne : I.Nonempty) (z : T) :
    {g : ReesQuotient hI →ₙ* T // g (reesZero hI hne) = z} ≃
      {f : S →ₙ* T // ∀ x ∈ I, f x = z} :=
  ⟨fun g ↦ ⟨g.val.comp (reesMk hI), fun _ hx ↦
     (congrArg g.val (reesMk_eq_reesZero_of_mem hne hx)).trans g.property⟩,
   fun f ↦ ⟨reesLift hI f.val fun _ hx _ hy ↦ (f.property _ hx).trans
       (f.property _ hy).symm, f.property _ hne.some_mem⟩,
   fun g ↦ Subtype.ext (reesLift_unique hI _
     (fun _ hx _ hy ↦ congrArg g.val (reesMk_eq_of_mem hx hy)) g.val rfl).symm,
   fun f ↦ Subtype.ext (reesLift_comp_reesMk hI f.val
     fun _ hx _ hy ↦ (f.property _ hx).trans (f.property _ hy).symm)⟩

private noncomputable def reesQuotientEquivOption (hne : I.Nonempty) :
    Option (Iᶜ : Set S) ≃ ReesQuotient hI :=
  Equiv.ofBijective (fun o ↦ o.elim (reesZero hI hne) fun x ↦ reesMk hI x.val)
    ⟨fun a b h ↦ match a, b with
      | none, none => rfl
      | none, some y => (y.property ((reesMk_eq_reesZero_iff hne).mp h.symm)).elim
      | some x, none => (x.property ((reesMk_eq_reesZero_iff hne).mp h)).elim
      | some x, some _ => congrArg some (Subtype.ext ((reesMk_eq_iff_of_notMem x.property).mp h)),
     fun q ↦ q.inductionOn fun x ↦ (Classical.em (x ∈ I)).elim
       (fun hx ↦ ⟨none, (reesMk_eq_reesZero_of_mem hne hx).symm⟩) fun hx ↦ ⟨some ⟨x, hx⟩, rfl⟩⟩

/-- If $I^c$ is finite, then the Rees quotient `ReesQuotient hI` is finite. -/
theorem finite_reesQuotient_of_compl_finite (hc : (Iᶜ : Set S).Finite) :
    Finite (ReesQuotient hI) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have := ((Set.compl_empty (α := S) ▸ hc : (Set.univ : Set S).Finite).to_subtype)
    have := Finite.of_equiv _ (Equiv.Set.univ S)
    exact Finite.of_surjective (reesMk hI) (reesMk_surjective hI)
  · have := hc.to_subtype; exact Finite.of_equiv _ (reesQuotientEquivOption hI hne)

/-- If $S$ is finite, then every Rees quotient `ReesQuotient hI` is finite. -/
theorem finite_reesQuotient [Finite S] : Finite (ReesQuotient hI) :=
  Finite.of_surjective (reesMk hI) (reesMk_surjective hI)

/-- Cardinality of a Rees quotient: $|S / I| = |S \setminus I| + 1$. -/
theorem nat_card_reesQuotient_eq_compl_add_one (hne : I.Nonempty) (hc : (Iᶜ : Set S).Finite) :
    Nat.card (ReesQuotient hI) = Nat.card (Iᶜ : Set S) + 1 := by
  have := hc.to_subtype
  rw [Nat.card_congr ((reesQuotientEquivOption hI hne).symm.trans
      (Equiv.optionEquivSumPUnit.{0} _)), Nat.card_sum, Nat.card_unique (α := Unit)]

/-- Cardinality identity for finite Rees quotients: $|S / I| + |I| = |S| + 1$. -/
theorem nat_card_reesQuotient_add_nat_card [Finite S] (hne : I.Nonempty) :
    Nat.card (ReesQuotient hI) + Nat.card I = Nat.card S + 1 := by
  classical
  have hsum : Nat.card I + Nat.card (Iᶜ : Set S) = Nat.card S := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl I)]
  rw [nat_card_reesQuotient_eq_compl_add_one hI hne (Set.toFinite _)]; omega
end ReesUniversalAndCardinality
end ReesQuotient

/-! ### 3. Decomposability, Set Powers, and Subsemigroup Powers -/

section PowersAndDecomposability
variable {S : Type*} [Semigroup S]
private lemma pnat_exists_add_eq_of_lt {m n : ℕ+} (h : m < n) : ∃ d : ℕ+, m + d = n := by
  have hlt : (m : ℕ) < (n : ℕ) := h; let d : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt⟩
  exact ⟨d, PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)⟩

/-- An element $x \in S$ is *decomposable* if $x = a b$ for some $a, b \in S$. -/
def IsDecomposable (x : S) : Prop := ∃ a b : S, a * b = x

lemma isDecomposable_def (x : S) : IsDecomposable x = ∃ a b : S, a * b = x := rfl

@[simp, grind =] theorem isDecomposable_iff {x : S} : IsDecomposable x ↔ ∃ a b, a * b = x := Iff.rfl

/-- An element $x \in S$ is *indecomposable* if it cannot be factored as $a b$ in $S$. -/
def IsIndecomposable (x : S) : Prop := ¬ IsDecomposable x

lemma isIndecomposable_def (x : S) : IsIndecomposable x = ¬ IsDecomposable x := rfl

@[simp, grind =] theorem isIndecomposable_iff {x : S} :
    IsIndecomposable x ↔ ¬ ∃ a b : S, a * b = x := Iff.rfl

/-- The $n$-fold multiplicative set power $V^n$ ($n \in \mathbb{N}_+$) of $V \subseteq S$. -/
def setMulPow (V : Set S) (n : ℕ+) : Set S :=
  Nat.rec V (fun _ acc ↦ {z : S | ∃ x ∈ acc, ∃ y ∈ V, x * y = z}) ((n : ℕ) - 1)

lemma setMulPow_def (V : Set S) (n : ℕ+) : setMulPow V n =
    Nat.rec V (fun _ acc ↦ {z : S | ∃ x ∈ acc, ∃ y ∈ V, x * y = z}) ((n : ℕ) - 1) := rfl

@[simp, grind =] theorem setMulPow_one (V : Set S) : setMulPow V 1 = V := rfl

@[simp, grind =] theorem setMulPow_succ (V : Set S) (n : ℕ+) :
    setMulPow V (n + 1) = {z : S | ∃ x ∈ setMulPow V n, ∃ y ∈ V, x * y = z} := by
  have := n.pos
  have h : ((n + 1 : ℕ+) : ℕ) - 1 = ((n : ℕ) - 1) + 1 := by rw [PNat.add_coe, PNat.one_coe]; omega
  rw [setMulPow_def, setMulPow_def, h]

theorem mem_setMulPow_succ_iff {V : Set S} {n : ℕ+} {z : S} :
    z ∈ setMulPow V (n + 1) ↔ ∃ x ∈ setMulPow V n, ∃ y ∈ V, x * y = z := by
  rw [setMulPow_succ, Set.mem_ofPred_eq]

theorem setMulPow_add (V : Set S) (m n : ℕ+) :
    setMulPow V (m + n) = {z : S | ∃ x ∈ setMulPow V m, ∃ y ∈ setMulPow V n, x * y = z} := by
  induction n using PNat.recOn with
  | one => exact setMulPow_succ V m
  | succ _ ih =>
    ext z; rw [← add_assoc, mem_setMulPow_succ_iff, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨_, hw, v, hv, rfl⟩; rw [ih, Set.mem_ofPred_eq] at hw
      rcases hw with ⟨x, hx, u, hu, rfl⟩
      exact ⟨x, hx, u * v, mem_setMulPow_succ_iff.mpr ⟨u, hu, v, hv, rfl⟩, (mul_assoc ..).symm⟩
    · rintro ⟨x, hx, _, hy, rfl⟩; rcases mem_setMulPow_succ_iff.mp hy with ⟨u, hu, v, hv, rfl⟩
      exact ⟨x * u, by rw [ih, Set.mem_ofPred_eq]; exact ⟨x, hx, u, hu, rfl⟩, v, hv, mul_assoc ..⟩

theorem setMulPow_mono {V W : Set S} (h : V ⊆ W) (n : ℕ+) : setMulPow V n ⊆ setMulPow W n :=
  PNat.recOn n h fun _ ih _ hz ↦ let ⟨x, hx, y, hy, e⟩ := mem_setMulPow_succ_iff.mp hz
    mem_setMulPow_succ_iff.mpr ⟨x, ih hx, y, h hy, e⟩

theorem ppow_mem_setMulPow {V : Set S} {x : S} (hx : x ∈ V) (n : ℕ+) :
    ppow x n ∈ setMulPow V n := PNat.recOn n hx fun k ih ↦ by
  rw [ppow_succ, mem_setMulPow_succ_iff]; exact ⟨ppow x k, ih, x, hx, rfl⟩

/-- Every $S^n = \mathrm{setMulPow}\;\mathrm{univ}\;n$ is a two-sided ideal of $S$. -/
theorem isTwoSidedIdeal_setMulPow_univ (n : ℕ+) :
    IsTwoSidedIdeal (setMulPow (Set.univ : Set S) n) :=
  PNat.recOn n isTwoSidedIdeal_univ fun _ ih ↦
    ⟨fun s _ hz ↦ let ⟨x, hx, y, _, e⟩ := mem_setMulPow_succ_iff.mp hz
       mem_setMulPow_succ_iff.mpr ⟨s * x, ih.1 s _ hx, y, trivial, by rw [mul_assoc, e]⟩,
     fun _ s hz ↦ let ⟨x, hx, y, _, e⟩ := mem_setMulPow_succ_iff.mp hz
       mem_setMulPow_succ_iff.mpr ⟨x, hx, y * s, trivial, by rw [← mul_assoc, e]⟩⟩

private lemma setMulPow_univ_anti {m n : ℕ+} (h : m ≤ n) :
    setMulPow (Set.univ : Set S) n ⊆ setMulPow (Set.univ : Set S) m := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Set.Subset.rfl
  · obtain ⟨d, rfl⟩ := pnat_exists_add_eq_of_lt hlt
    intro _ hz; rw [setMulPow_add] at hz; rcases hz with ⟨_, hx, y, _, rfl⟩
    exact (isTwoSidedIdeal_setMulPow_univ m).2 _ y hx

theorem setMulPow_subset_subsemigroup {T : Subsemigroup S} {V : Set S} (hV : V ⊆ T) (n : ℕ+) :
    setMulPow V n ⊆ T :=
  PNat.recOn n hV fun _ ih _ hz ↦ let ⟨_, hx, _, hy, e⟩ := mem_setMulPow_succ_iff.mp hz
    e ▸ T.mul_mem (ih hx) (hV hy)

/-- Membership in `Subsemigroup.closure V` coincides with membership in some `setMulPow V n`. -/
theorem mem_closure_iff_exists_setMulPow {V : Set S} {x : S} :
    x ∈ Subsemigroup.closure V ↔ ∃ n : ℕ+, x ∈ setMulPow V n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ setMulPow_subset_subsemigroup Subsemigroup.subset_closure n hn⟩
  let P : Subsemigroup S := ⟨{y | ∃ n : ℕ+, y ∈ setMulPow V n}, fun ⟨m, hm⟩ ⟨n, hn⟩ ↦
    ⟨m + n, by rw [setMulPow_add]; exact ⟨_, hm, _, hn, rfl⟩⟩⟩
  exact (Subsemigroup.closure_le (S := P)).mpr (fun _ hy ↦ ⟨1, hy⟩) hx

private lemma finite_setMulPow_of_finite {V : Set S} (hV : V.Finite) (n : ℕ+) :
    (setMulPow V n).Finite :=
  PNat.recOn n hV fun _ ih ↦ ((ih.prod hV).image (fun p : S × S ↦ p.1 * p.2)).subset fun _ hz ↦
    let ⟨x, hx, y, hy, e⟩ := mem_setMulPow_succ_iff.mp hz; ⟨(x, y), ⟨hx, hy⟩, e⟩

theorem mul_mem_setMulPow_subsemigroup (T : Subsemigroup S) {n : ℕ+} {a b : S}
    (ha : a ∈ setMulPow (T : Set S) n) (hb : b ∈ T) : a * b ∈ setMulPow (T : Set S) n :=
  PNat.recOn n (fun ha ↦ T.mul_mem ha hb)
    (fun _ _ ha ↦ let ⟨x, hx, y, hy, e⟩ := mem_setMulPow_succ_iff.mp ha
      mem_setMulPow_succ_iff.mpr ⟨x, hx, y * b, T.mul_mem hy hb, by rw [← mul_assoc, e]⟩) ha

/-- The $n$-th power subsemigroup $T^n \le T$ ($n \in \mathbb{N}_+$) of a subsemigroup $T \le S$. -/
def subsemigroupPow (T : Subsemigroup S) (n : ℕ+) : Subsemigroup S :=
  ⟨setMulPow (T : Set S) n, fun ha hb ↦
    mul_mem_setMulPow_subsemigroup T ha (setMulPow_subset_subsemigroup Set.Subset.rfl n hb)⟩

lemma subsemigroupPow_def (T : Subsemigroup S) (n : ℕ+) :
    (subsemigroupPow T n : Set S) = setMulPow (T : Set S) n := rfl

@[simp, grind =] theorem coe_subsemigroupPow (T : Subsemigroup S) (n : ℕ+) :
    (subsemigroupPow T n : Set S) = setMulPow (T : Set S) n := rfl

@[simp, grind =] theorem mem_subsemigroupPow_iff {T : Subsemigroup S} {n : ℕ+} {x : S} :
    x ∈ subsemigroupPow T n ↔ x ∈ setMulPow (T : Set S) n := Iff.rfl

@[simp] theorem subsemigroupPow_one (T : Subsemigroup S) : subsemigroupPow T 1 = T :=
  SetLike.coe_injective (setMulPow_one (T : Set S))

theorem subsemigroupPow_le (T : Subsemigroup S) (n : ℕ+) : subsemigroupPow T n ≤ T :=
  setMulPow_subset_subsemigroup Set.Subset.rfl n

private lemma setMulPow_closure_subset (F : Set S) (n : ℕ+) :
    setMulPow (Subsemigroup.closure F : Set S) n ⊆ ⋃ L : {L : ℕ+ // n ≤ L}, setMulPow F L.val :=
  PNat.recOn n (fun _ hx ↦ let ⟨L, hL⟩ := mem_closure_iff_exists_setMulPow.mp hx
      Set.mem_iUnion.mpr ⟨⟨L, (PNat.coe_le_coe _ _).mp L.pos⟩, hL⟩)
    fun _ ih _ hx ↦ by
      rcases mem_setMulPow_succ_iff.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Set.mem_iUnion.mp (ih ha) with ⟨⟨L₁, hL₁⟩, haL⟩
      obtain ⟨L₂, hbL⟩ := mem_closure_iff_exists_setMulPow.mp hb
      exact Set.mem_iUnion.mpr ⟨⟨L₁ + L₂, (PNat.coe_le_coe _ _).mp (Nat.add_le_add hL₁ L₂.pos)⟩,
        by rw [setMulPow_add]; exact ⟨a, haL, b, hbL, rfl⟩⟩

/-- Every power subsemigroup $T^n$ of a finitely generated subsemigroup is finitely generated. -/
theorem isMulFG_subsemigroupPow {T : Subsemigroup S} (hT : IsMulFG T) (n : ℕ+) :
    IsMulFG (subsemigroupPow T n) := by
  obtain ⟨F, hF_fin, hF_eq⟩ := Subsemigroup.isMulFG_iff_finite.mp hT
  let idx : Set ℕ+ := {m | (n : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < 2 * (n : ℕ)}
  let G : Set S := ⋃ m ∈ idx, setMulPow F m
  have hidx_fin : idx.Finite := ((Set.finite_lt_nat (2 * (n : ℕ))).preimage fun _ _ _ _ h ↦
    PNat.coe_injective h).subset fun _ hm ↦ hm.2
  have hG_le : Subsemigroup.closure G ≤ subsemigroupPow T n :=
    Subsemigroup.closure_le.mpr fun _ hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨m, ⟨hm_ge, _⟩, hxm⟩
      have hxT := setMulPow_mono (hF_eq ▸ Subsemigroup.subset_closure) m hxm
      rcases eq_or_lt_of_le ((PNat.coe_le_coe _ _).mp hm_ge) with rfl | hlt
      · exact hxT
      · obtain ⟨d, rfl⟩ := pnat_exists_add_eq_of_lt hlt
        rw [setMulPow_add] at hxT; rcases hxT with ⟨a, ha, b, hb, rfl⟩
        exact mul_mem_setMulPow_subsemigroup T ha
          (setMulPow_subset_subsemigroup Set.Subset.rfl d hb)
  have hle_G : subsemigroupPow T n ≤ Subsemigroup.closure G := fun _ hx ↦ by
    rcases Set.mem_iUnion.mp (setMulPow_closure_subset F n (hF_eq.symm ▸ hx)) with ⟨⟨L, hLn⟩, hxL⟩
    have hsplit : ∀ k : ℕ, (n : ℕ) ≤ k → ∀ (L' : ℕ+), (L' : ℕ) = k →
        setMulPow F L' ⊆ Subsemigroup.closure G := fun k ↦ Nat.strong_induction_on k
      fun k ih hk L' hL'eq ↦ by
        by_cases hlt : k < 2 * (n : ℕ)
        · exact fun _ hy ↦
            Subsemigroup.subset_closure (Set.mem_biUnion ⟨hL'eq ▸ hk, hL'eq ▸ hlt⟩ hy)
        · push Not at hlt; have := n.pos; let L₀ : ℕ+ := ⟨k - (n : ℕ), by omega⟩
          have hL₀ : L₀ + n = L' := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
          intro _ hy; rw [← hL₀, setMulPow_add] at hy; rcases hy with ⟨a, ha, b, hb, rfl⟩
          exact (Subsemigroup.closure G).mul_mem
            (ih (k - (n : ℕ)) (by omega) (by omega) L₀ rfl ha)
            (Subsemigroup.subset_closure (Set.mem_biUnion ⟨le_rfl, by omega⟩ hb))
    exact hsplit (L : ℕ) hLn L rfl hxL
  exact Subsemigroup.isMulFG_iff_finite.mpr
    ⟨G, hidx_fin.biUnion fun m _ ↦ finite_setMulPow_of_finite hF_fin m, le_antisymm hG_le hle_G⟩
end PowersAndDecomposability

/-! ### 4. Null Semigroups, Nilpotent Semigroups, and Ideal Extensions -/

section NullAndNilpotentDefs
/-- An element $z \in S$ is a *two-sided absorbing zero* if $z x = z$ and $x z = z$. -/
def IsZeroElem {S : Type*} [Semigroup S] (z : S) : Prop := ∀ x : S, z * x = z ∧ x * z = z

lemma isZeroElem_def {S : Type*} [Semigroup S] (z : S) :
    IsZeroElem z = ∀ x : S, z * x = z ∧ x * z = z := rfl

@[simp, grind =] theorem isZeroElem_iff {S : Type*} [Semigroup S] {z : S} :
    IsZeroElem z ↔ ∀ x : S, z * x = z ∧ x * z = z := Iff.rfl

/-- A semigroup $S$ is a *null semigroup* if all binary products equal a constant element $z$. -/
def IsNullSemigroup (S : Type*) [Semigroup S] : Prop := ∃ z : S, ∀ x y : S, x * y = z

lemma isNullSemigroup_def (S : Type*) [Semigroup S] :
    IsNullSemigroup S = ∃ z : S, ∀ x y : S, x * y = z := rfl

@[simp, grind =] theorem isNullSemigroup_iff {S : Type*} [Semigroup S] :
    IsNullSemigroup S ↔ ∃ z : S, ∀ x y : S, x * y = z := Iff.rfl

/-- A semigroup $S$ is *$k$-nilpotent* ($k \in \mathbb{N}_+$) if every $k$-fold product in $S$
equals a fixed element $z \in S$. -/
def IsNilpotentOfClass (S : Type*) [Semigroup S] (k : ℕ+) : Prop :=
  ∃ z : S, ∀ x ∈ setMulPow (Set.univ : Set S) k, x = z

lemma isNilpotentOfClass_def (S : Type*) [Semigroup S] (k : ℕ+) :
    IsNilpotentOfClass S k = ∃ z : S, ∀ x ∈ setMulPow (Set.univ : Set S) k, x = z := rfl

@[simp, grind =] theorem isNilpotentOfClass_iff {S : Type*} [Semigroup S] {k : ℕ+} :
    IsNilpotentOfClass S k ↔ ∃ z : S, ∀ x ∈ setMulPow (Set.univ : Set S) k, x = z := Iff.rfl

/-- A semigroup $S$ is *nilpotent* if it is $k$-nilpotent for some $k \in \mathbb{N}_+$. -/
def IsNilpotentSemigroup (S : Type*) [Semigroup S] : Prop := ∃ k : ℕ+, IsNilpotentOfClass S k

lemma isNilpotentSemigroup_def (S : Type*) [Semigroup S] :
    IsNilpotentSemigroup S = ∃ k : ℕ+, IsNilpotentOfClass S k := rfl

@[simp, grind =] theorem isNilpotentSemigroup_iff {S : Type*} [Semigroup S] :
    IsNilpotentSemigroup S ↔ ∃ k : ℕ+, IsNilpotentOfClass S k := Iff.rfl

/-- Null semigroups coincide with $2$-nilpotent semigroups. -/
theorem isNullSemigroup_iff_isNilpotentOfClass_two (S : Type*) [Semigroup S] :
    IsNullSemigroup S ↔ IsNilpotentOfClass S 2 := by
  have h2 : (2 : ℕ+) = 1 + 1 := rfl
  simp only [isNullSemigroup_iff, isNilpotentOfClass_iff, h2, mem_setMulPow_succ_iff,
    setMulPow_one, Set.mem_univ, true_and]
  exact exists_congr fun z ↦ ⟨fun h _ ⟨x, y, hx⟩ ↦ hx ▸ h x y, fun h x y ↦ h (x * y) ⟨x, y, rfl⟩⟩

/-- A semigroup $S$ is an *ideal extension by a null semigroup* over $I \subseteq S$ if $I$ is a
two-sided ideal whose Rees quotient $S / I$ is a null semigroup. -/
def IsIdealExtensionByNull (S : Type*) [Semigroup S] (I : Set S) : Prop :=
  ∃ hI : IsTwoSidedIdeal I, IsNullSemigroup (ReesQuotient hI)

lemma isIdealExtensionByNull_def (S : Type*) [Semigroup S] (I : Set S) :
    IsIdealExtensionByNull S I = ∃ hI : IsTwoSidedIdeal I, IsNullSemigroup (ReesQuotient hI) := rfl

@[simp, grind =] theorem isIdealExtensionByNull_iff {S : Type*} [Semigroup S] {I : Set S} :
    IsIdealExtensionByNull S I ↔ ∃ hI : IsTwoSidedIdeal I, IsNullSemigroup (ReesQuotient hI) :=
  Iff.rfl
end NullAndNilpotentDefs

section NullAndNilpotentTheory
variable {S : Type*} [Semigroup S]
/-- A two-sided absorbing zero element is unique if it exists. -/
theorem IsZeroElem.unique {z₁ z₂ : S} (h₁ : IsZeroElem z₁) (h₂ : IsZeroElem z₂) : z₁ = z₂ :=
  (h₁ z₂).1.symm.trans (h₂ z₁).2

/-- The collapsed element `reesZero hI hne` is a two-sided zero of `ReesQuotient hI`. -/
theorem isZeroElem_reesZero {I : Set S} (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) :
    IsZeroElem (reesZero hI hne) := fun q ↦ ⟨reesZero_mul hne q, mul_reesZero hne q⟩

private lemma IsNilpotentOfClass.isZeroElem_of_forall_eq {k : ℕ+} {z : S}
    (hz : ∀ x ∈ setMulPow (Set.univ : Set S) k, x = z) : IsZeroElem z := by
  have hzm : z ∈ setMulPow (Set.univ : Set S) k := by
    have hpow := ppow_mem_setMulPow (Set.mem_univ z) k; rwa [hz (ppow z k) hpow] at hpow
  exact fun x ↦ ⟨hz _ ((isTwoSidedIdeal_setMulPow_univ k).2 _ x hzm),
    hz _ ((isTwoSidedIdeal_setMulPow_univ k).1 x _ hzm)⟩

/-- Every $k$-nilpotent semigroup admits a unique two-sided absorbing zero element. -/
theorem IsNilpotentOfClass.existsUnique_isZeroElem {k : ℕ+} (hS : IsNilpotentOfClass S k) :
    ∃! z : S, IsZeroElem z :=
  let ⟨z, hz⟩ := hS; have h0 := IsNilpotentOfClass.isZeroElem_of_forall_eq hz
  ⟨z, h0, fun _ hw ↦ hw.unique h0⟩

/-- Every $k$-nilpotent semigroup has unique idempotent equal to its zero element. -/
theorem IsNilpotentOfClass.isIdempotentElem_iff_eq_of_isZeroElem {k : ℕ+}
    (hS : IsNilpotentOfClass S k) {z : S} (hz : IsZeroElem z) {x : S} :
    IsIdempotentElem x ↔ x = z :=
  ⟨fun hx ↦ let ⟨_, hz₀⟩ := hS
    (IsIdempotentElem.ppow_eq hx k).symm.trans
      ((hz₀ (ppow x k) (ppow_mem_setMulPow (Set.mem_univ x) k)).trans
        ((IsNilpotentOfClass.isZeroElem_of_forall_eq hz₀).unique hz)),
   fun hxz ↦ hxz ▸ (hz z).1⟩

/-- In a $k$-nilpotent semigroup with zero $z$, every power $x^m$ with $k \le m$ equals $z$. -/
theorem IsNilpotentOfClass.ppow_eq_of_le {k m : ℕ+} (hS : IsNilpotentOfClass S k) {z : S}
    (hz : IsZeroElem z) (hkm : k ≤ m) (x : S) : ppow x m = z :=
  let ⟨_, hz₀⟩ := hS
  (hz₀ (ppow x m) (setMulPow_univ_anti hkm (ppow_mem_setMulPow (Set.mem_univ x) m))).trans
    ((IsNilpotentOfClass.isZeroElem_of_forall_eq hz₀).unique hz)

private lemma IsNilpotentSemigroup.forall_exists_ppow_succ_eq (hS : IsNilpotentSemigroup S) :
    ∀ x : S, ∃ n : ℕ+, ppow x (n + 1) = ppow x n :=
  let ⟨k, z, hz⟩ := hS; have h0 := IsNilpotentOfClass.isZeroElem_of_forall_eq hz
  have hle : k ≤ k + 1 := (PNat.coe_le_coe _ _).mp (Nat.le_succ _)
  fun x ↦ ⟨k, (IsNilpotentOfClass.ppow_eq_of_le ⟨z, hz⟩ h0 hle x).trans
    (IsNilpotentOfClass.ppow_eq_of_le ⟨z, hz⟩ h0 le_rfl x).symm⟩

/-- Every nilpotent semigroup is periodic. -/
theorem IsNilpotentSemigroup.isPeriodic (hS : IsNilpotentSemigroup S) : IsPeriodic S :=
  (isPeriodic_and_isAperiodic_iff.mpr hS.forall_exists_ppow_succ_eq).1

/-- Every nilpotent semigroup is aperiodic. -/
theorem IsNilpotentSemigroup.isAperiodic (hS : IsNilpotentSemigroup S) : IsAperiodic S :=
  (isPeriodic_and_isAperiodic_iff.mpr hS.forall_exists_ppow_succ_eq).2

/-- Every nilpotent semigroup is combinatorial. -/
theorem IsNilpotentSemigroup.isCombinatorial (hS : IsNilpotentSemigroup S) : IsCombinatorial S := by
  obtain ⟨k, z, hz⟩ := hS; have h0 := IsNilpotentOfClass.isZeroElem_of_forall_eq hz
  have hleft : ∀ {a b : S}, GreenLLE a b → GreenLLE b a → a ≠ b → a = z := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩ hne; cases u with
    | one => exact (hne (WithOne.coe_inj.mp (by rwa [one_mul] at hu)).symm).elim
    | coe s => cases v with
      | one => exact (hne (WithOne.coe_inj.mp (by rwa [one_mul] at hv))).elim
      | coe t =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu hv
        have hstep : (s * t) * a = a := by rw [mul_assoc, hv, hu]
        have hk : ppow (s * t) k * a = a := PNat.recOn k hstep fun _ ih ↦ by
          rw [ppow_succ, mul_assoc, hstep, ih]
        rw [IsNilpotentOfClass.ppow_eq_of_le ⟨z, hz⟩ h0 le_rfl (s * t), (h0 a).1] at hk
        exact hk.symm
  intro a b hab; by_contra hne
  exact hne ((hleft hab.greenL.1 hab.greenL.2 hne).trans
    (hleft hab.greenL.2 hab.greenL.1 (Ne.symm hne)).symm)

/-- Every finitely generated nilpotent semigroup is finite. -/
theorem IsNilpotentSemigroup.finite_of_isMulFG [IsMulFG S] (hS : IsNilpotentSemigroup S) :
    Finite S := by
  obtain ⟨k, z, hz⟩ := hS; obtain ⟨F, hF_fin, hF_eq⟩ := Semigroup.exists_finite_of_isMulFG S
  let idx : Set ℕ+ := {m | (m : ℕ) < (k : ℕ)}
  have hidx_fin : idx.Finite :=
    (Set.finite_lt_nat (k : ℕ)).preimage fun _ _ _ _ h ↦ PNat.coe_injective h
  refine Set.finite_univ_iff.mp (((hidx_fin.biUnion fun m _ ↦
    finite_setMulPow_of_finite hF_fin m).insert z).subset fun x _ ↦ ?_)
  obtain ⟨m, hm⟩ := mem_closure_iff_exists_setMulPow.mp (hF_eq.symm ▸ Subsemigroup.mem_top x)
  by_cases hlt : (m : ℕ) < (k : ℕ)
  · exact Or.inr (Set.mem_biUnion hlt hm)
  · push Not at hlt
    exact Or.inl (hz x (setMulPow_univ_anti ((PNat.coe_le_coe _ _).mp hlt)
      (setMulPow_mono (Set.subset_univ F) m hm)))

private lemma val_mul_finMonogenic_one {k : ℕ+} (a b : FinMonogenic k 1) :
    (a * b).val.val = min (a.val.val + b.val.val + 1) ((k : ℕ) - 1) := by
  rw [FinMonogenic.val_mul, finMonogenicClamp_def]
  have hmod : (a.val.val + b.val.val + 1 - ((k : ℕ) - 1)) % ((1 : ℕ+) : ℕ) = 0 := Nat.mod_one _
  split_ifs with hlt
  · exact (min_eq_left (Nat.le_of_lt hlt)).symm
  · rw [hmod, Nat.add_zero]; exact (min_eq_right (Nat.le_of_not_lt hlt)).symm

/-- The monogenic semigroup `Semigroup.FinMonogenic k 1` is $k$-nilpotent. -/
theorem isNilpotentOfClass_finMonogenic_one (k : ℕ+) : IsNilpotentOfClass (FinMonogenic k 1) k := by
  have := k.pos; have h1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  refine ⟨⟨⟨(k : ℕ) - 1, by rw [h1]; omega⟩⟩, ?_⟩
  have hmin : ∀ n : ℕ+, ∀ y ∈ setMulPow (Set.univ : Set (FinMonogenic k 1)) n,
      min ((n : ℕ) - 1) ((k : ℕ) - 1) ≤ y.val.val := fun n ↦
    PNat.recOn n (fun _ _ ↦ Nat.zero_le _) fun m ih _ hy ↦ by
      rcases mem_setMulPow_succ_iff.mp hy with ⟨a, ha, _, _, rfl⟩
      have := ih a ha; have := m.pos; rw [val_mul_finMonogenic_one]
      have hs : ((m + 1 : ℕ+) : ℕ) - 1 = (m : ℕ) := by rw [PNat.add_coe, h1]; omega
      rw [hs]; omega
  intro x hx; have hge := hmin k x hx; rw [min_self] at hge
  have : x.val.val < (k : ℕ) + ((1 : ℕ+) : ℕ) - 1 := x.val.isLt
  exact FinMonogenic.ext (Fin.ext (by change x.val.val = (k : ℕ) - 1; omega))

/-- `Semigroup.FinMonogenic 2 1` is a null semigroup. -/
theorem isNullSemigroup_finMonogenic_two_one : IsNullSemigroup (FinMonogenic 2 1) :=
  (isNullSemigroup_iff_isNilpotentOfClass_two _).mpr (isNilpotentOfClass_finMonogenic_one 2)

/-- `Semigroup.FinMonogenic 2 1` is nontrivial. -/
theorem nontrivial_finMonogenic_two_one : Nontrivial (FinMonogenic 2 1) :=
  ⟨⟨FinMonogenic.gen, ⟨⟨1, by decide⟩⟩, fun h ↦ by
    have := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.val) h; simp [FinMonogenic.val_gen] at this⟩⟩

/-- For nonempty $I \subseteq S$, $S$ is an ideal extension of $I$ by a null semigroup iff $I$ is a
two-sided ideal containing every product $x y$ ($x, y \in S$). -/
theorem isIdealExtensionByNull_iff_of_nonempty {I : Set S} (hne : I.Nonempty) :
    IsIdealExtensionByNull S I ↔ IsTwoSidedIdeal I ∧ ∀ x y : S, x * y ∈ I := by
  refine ⟨fun ⟨hI, z, hz⟩ ↦ ⟨hI, fun x y ↦ ?_⟩,
    fun ⟨hI, hxy⟩ ↦ ⟨hI, reesZero hI hne, fun p q ↦ p.inductionOn fun x ↦ q.inductionOn fun y ↦
      (map_mul (reesMk hI) x y).symm.trans (reesMk_eq_reesZero_of_mem hne (hxy x y))⟩⟩
  have hzz : z = reesZero hI hne :=
    IsZeroElem.unique (fun q ↦ ⟨hz z q, hz q z⟩) (isZeroElem_reesZero hI hne)
  rw [← reesMk_eq_reesZero_iff hne, map_mul]; exact (hz (reesMk hI x) (reesMk hI y)).trans hzz
end NullAndNilpotentTheory

/-! ### 5. Bands, Left-Zero, Right-Zero, and Rectangular Bands -/

section Bands
/-- A semigroup $S$ is a *band* (idempotent semigroup) if $x^2 = x$ for all $x \in S$. -/
def IsBand (S : Type*) [Semigroup S] : Prop := ∀ x : S, x * x = x

lemma isBand_def (S : Type*) [Semigroup S] : IsBand S = ∀ x : S, x * x = x := rfl

@[simp, grind =] theorem isBand_iff {S : Type*} [Semigroup S] :
    IsBand S ↔ ∀ x : S, x * x = x := Iff.rfl

/-- Every band is aperiodic. -/
theorem IsBand.isAperiodic {S : Type*} [Semigroup S] (hS : IsBand S) : IsAperiodic S :=
  isAperiodic_of_forall_exists_ppow_succ_eq fun x ↦ ⟨1, by rw [ppow_succ, ppow_one, hS x]⟩

/-- A semigroup $S$ is a *left-zero semigroup* if $x y = x$ for all $x, y \in S$. -/
def IsLeftZeroSemigroup (S : Type*) [Semigroup S] : Prop := ∀ x y : S, x * y = x

lemma isLeftZeroSemigroup_def (S : Type*) [Semigroup S] :
    IsLeftZeroSemigroup S = ∀ x y : S, x * y = x := rfl

@[simp, grind =] theorem isLeftZeroSemigroup_iff {S : Type*} [Semigroup S] :
    IsLeftZeroSemigroup S ↔ ∀ x y : S, x * y = x := Iff.rfl

/-- A semigroup $S$ is a *right-zero semigroup* if $x y = y$ for all $x, y \in S$. -/
def IsRightZeroSemigroup (S : Type*) [Semigroup S] : Prop := ∀ x y : S, x * y = y

lemma isRightZeroSemigroup_def (S : Type*) [Semigroup S] :
    IsRightZeroSemigroup S = ∀ x y : S, x * y = y := rfl

@[simp, grind =] theorem isRightZeroSemigroup_iff {S : Type*} [Semigroup S] :
    IsRightZeroSemigroup S ↔ ∀ x y : S, x * y = y := Iff.rfl

/-- A semigroup $S$ is a *rectangular band* if $x y x = x$ for all $x, y \in S$. -/
def IsRectangularBand (S : Type*) [Semigroup S] : Prop := ∀ x y : S, x * y * x = x

lemma isRectangularBand_def (S : Type*) [Semigroup S] :
    IsRectangularBand S = ∀ x y : S, x * y * x = x := rfl

@[simp, grind =] theorem isRectangularBand_iff {S : Type*} [Semigroup S] :
    IsRectangularBand S ↔ ∀ x y : S, x * y * x = x := Iff.rfl

/-- Wrapper equipping any type `α` with the left-zero semigroup multiplication `x * y = x`. -/
@[ext] structure LeftZeroSemigroup (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α
  deriving DecidableEq
namespace LeftZeroSemigroup
/-- Canonical bijection `LeftZeroSemigroup α ≃ α`. -/
def equiv (α : Type*) : LeftZeroSemigroup α ≃ α := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {α : Type*} (x : LeftZeroSemigroup α) :
    equiv α x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = ⟨a⟩ := rfl

/-- Semigroup structure on `LeftZeroSemigroup α` with `x * y = x`. -/
instance instSemigroup (α : Type*) : Semigroup (LeftZeroSemigroup α) where
  mul x _ := x; mul_assoc _ _ _ := rfl

@[simp, grind =] theorem mul_eq {α : Type*} (x y : LeftZeroSemigroup α) : x * y = x := rfl

instance instFinite {α : Type*} [Finite α] : Finite (LeftZeroSemigroup α) :=
  Finite.of_equiv α (equiv α).symm

instance instNonempty {α : Type*} [Nonempty α] : Nonempty (LeftZeroSemigroup α) :=
  Nonempty.map mk ‹Nonempty α›

instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (LeftZeroSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

theorem isLeftZeroSemigroup (α : Type*) : IsLeftZeroSemigroup (LeftZeroSemigroup α) := fun _ _ ↦ rfl
end LeftZeroSemigroup
/-- Wrapper equipping any type `α` with the right-zero semigroup multiplication `x * y = y`. -/
@[ext] structure RightZeroSemigroup (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α
  deriving DecidableEq
namespace RightZeroSemigroup
/-- Canonical bijection `RightZeroSemigroup α ≃ α`. -/
def equiv (α : Type*) : RightZeroSemigroup α ≃ α := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {α : Type*} (x : RightZeroSemigroup α) :
    equiv α x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = ⟨a⟩ := rfl

/-- Semigroup structure on `RightZeroSemigroup α` with `x * y = y`. -/
instance instSemigroup (α : Type*) : Semigroup (RightZeroSemigroup α) where
  mul _ y := y; mul_assoc _ _ _ := rfl

@[simp, grind =] theorem mul_eq {α : Type*} (x y : RightZeroSemigroup α) : x * y = y := rfl

instance instFinite {α : Type*} [Finite α] : Finite (RightZeroSemigroup α) :=
  Finite.of_equiv α (equiv α).symm

instance instNonempty {α : Type*} [Nonempty α] : Nonempty (RightZeroSemigroup α) :=
  Nonempty.map mk ‹Nonempty α›

instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (RightZeroSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

theorem isRightZeroSemigroup (α : Type*) : IsRightZeroSemigroup (RightZeroSemigroup α) :=
  fun _ _ ↦ rfl
end RightZeroSemigroup

section RectangularBandStructure
variable {S : Type*} [Semigroup S]
/-- Every left-zero semigroup is a rectangular band. -/
theorem IsLeftZeroSemigroup.isRectangularBand (hS : IsLeftZeroSemigroup S) :
    IsRectangularBand S := fun x y ↦ by rw [hS x y, hS x x]

/-- Every right-zero semigroup is a rectangular band. -/
theorem IsRightZeroSemigroup.isRectangularBand (hS : IsRightZeroSemigroup S) :
    IsRectangularBand S := fun x y ↦ by rw [hS x y, hS y x]

/-- Every rectangular band is a band ($x^2 = x$). -/
theorem IsRectangularBand.isBand (hS : IsRectangularBand S) : IsBand S := fun x ↦ by
  have h := hS x (x * x); rwa [← mul_assoc, hS x x] at h

/-- Rectangular identity $x y z = x z$ in any rectangular band. -/
theorem IsRectangularBand.mul_middle (hS : IsRectangularBand S) (x y z : S) : x * y * z = x * z :=
  calc x * y * z = (x * z * x) * y * z := by rw [hS x z]
    _ = x * (z * (x * y) * z) := by simp only [mul_assoc]
    _ = x * z := by rw [hS z (x * y)]

/-- A semigroup $S$ is a rectangular band iff it is a band satisfying $x y z = x z$. -/
theorem isRectangularBand_iff_isBand_and_mul_middle :
    IsRectangularBand S ↔ IsBand S ∧ ∀ x y z : S, x * y * z = x * z :=
  ⟨fun h ↦ ⟨h.isBand, h.mul_middle⟩, fun ⟨hB, hM⟩ x y ↦ (hM x y x).trans (hB x)⟩

/-- Every rectangular band is aperiodic. -/
theorem IsRectangularBand.isAperiodic (hS : IsRectangularBand S) : IsAperiodic S :=
  hS.isBand.isAperiodic

/-- A band $S$ is commutative iff it is an inverse semigroup (`Semigroup.HasUniqueInverses S`). -/
theorem IsBand.comm_iff_hasUniqueInverses (hS : IsBand S) :
    (∀ x y : S, x * y = y * x) ↔ HasUniqueInverses S := by
  rw [hasUniqueInverses_iff_isRegular_and_comm]
  exact ⟨fun hc ↦ ⟨fun a ↦ ⟨a, by simp only [isInnerInverse_iff, hS a]⟩, fun _ _ _ _ ↦ hc _ _⟩,
    fun ⟨_, hc⟩ x y ↦ hc (hS x) (hS y)⟩

/-- The direct product of a left-zero semigroup and a right-zero semigroup is a rectangular band. -/
theorem isRectangularBand_prod {L R : Type*} [Semigroup L] [Semigroup R]
    (hL : IsLeftZeroSemigroup L) (hR : IsRightZeroSemigroup R) : IsRectangularBand (L × R) :=
  fun x y ↦ Prod.ext (by change x.1 * y.1 * x.1 = x.1; rw [hL x.1 y.1, hL x.1 x.1])
    (by change x.2 * y.2 * x.2 = x.2; rw [hR x.2 y.2, hR y.2 x.2])

/-- The left-multiple subsemigroup $S e = \{x e \mid x \in S\}$ at an element $e \in S$. -/
def leftMulSubsemigroup (e : S) : Subsemigroup S :=
  ⟨{y | ∃ x, y = x * e}, by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * e * y, by simp [mul_assoc]⟩⟩

@[simp, grind =] theorem mem_leftMulSubsemigroup_iff {e y : S} :
    y ∈ leftMulSubsemigroup e ↔ ∃ x, y = x * e := Iff.rfl

/-- The right-multiple subsemigroup $e S = \{e x \mid x \in S\}$ at an element $e \in S$. -/
def rightMulSubsemigroup (e : S) : Subsemigroup S :=
  ⟨{y | ∃ x, y = e * x}, by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * e * y, by simp [mul_assoc]⟩⟩

@[simp, grind =] theorem mem_rightMulSubsemigroup_iff {e y : S} :
    y ∈ rightMulSubsemigroup e ↔ ∃ x, y = e * x := Iff.rfl

/-- In a rectangular band $S$, $S e$ is a left-zero subsemigroup. -/
theorem IsRectangularBand.isLeftZeroSemigroup_leftMulSubsemigroup (hS : IsRectangularBand S)
    (e : S) : IsLeftZeroSemigroup (leftMulSubsemigroup e) := by
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; apply Subtype.ext
  change (x * e) * (y * e) = x * e; rw [← mul_assoc, mul_assoc x, hS.mul_middle]

/-- In a rectangular band $S$, $e S$ is a right-zero subsemigroup. -/
theorem IsRectangularBand.isRightZeroSemigroup_rightMulSubsemigroup (hS : IsRectangularBand S)
    (e : S) : IsRightZeroSemigroup (rightMulSubsemigroup e) := by
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; apply Subtype.ext
  change (e * x) * (e * y) = e * y; rw [← mul_assoc, mul_assoc e, hS.mul_middle]

/-- Rectangular band decomposition: for any $e \in S$, $S \simeq^* (S e) \times (e S)$ via
$x \mapsto (x e, e x)$ with inverse $(a, b) \mapsto a b$. -/
def IsRectangularBand.mulEquivProd (hS : IsRectangularBand S) (e : S) :
    S ≃* leftMulSubsemigroup e × rightMulSubsemigroup e where
  toFun x := (⟨x * e, x, rfl⟩, ⟨e * x, x, rfl⟩)
  invFun p := p.1.val * p.2.val
  left_inv x := by change (x * e) * (e * x) = x; rw [← mul_assoc, mul_assoc x, hS.isBand e, hS x e]
  right_inv := by
    rintro ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (x * e) * (e * y) * e = x * e; rw [mul_assoc x, hS.mul_middle]
    · change e * ((x * e) * (e * y)) = e * y
      rw [← mul_assoc, ← mul_assoc, mul_assoc e, hS.mul_middle]
  map_mul' x y := Prod.ext
    (Subtype.ext (by change (x * y) * e = (x * e) * (y * e)
                     rw [hS.mul_middle, ← mul_assoc, mul_assoc x, hS.mul_middle]))
    (Subtype.ext (by change e * (x * y) = (e * x) * (e * y)
                     rw [← mul_assoc, hS.mul_middle, ← mul_assoc, mul_assoc e, hS.mul_middle]))

@[simp, grind =] theorem IsRectangularBand.mulEquivProd_apply_fst_coe (hS : IsRectangularBand S)
    (e x : S) : (((hS.mulEquivProd e x).1 : leftMulSubsemigroup e) : S) = x * e := rfl

@[simp, grind =] theorem IsRectangularBand.mulEquivProd_apply_snd_coe (hS : IsRectangularBand S)
    (e x : S) : (((hS.mulEquivProd e x).2 : rightMulSubsemigroup e) : S) = e * x := rfl

@[simp, grind =] theorem IsRectangularBand.mulEquivProd_symm_apply (hS : IsRectangularBand S)
    (e : S) (p : leftMulSubsemigroup e × rightMulSubsemigroup e) :
    (hS.mulEquivProd e).symm p = p.1.val * p.2.val := rfl
end RectangularBandStructure
end Bands

/-! ### 6. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses
/-- Positive and negative `[Nontrivial]` witnesses for `IsTwoSidedIdeal` and finite `ReesQuotient`
cardinality on `ℤ` and `Multiplicative ℕ`. -/
theorem exists_nontrivial_ideal_and_reesQuotient_witnesses :
    (IsTwoSidedIdeal ({(0 : ℤ)} : Set ℤ) ∧ ¬ IsTwoSidedIdeal ({(1 : ℤ)} : Set ℤ)) ∧
      ∃ (S : Type) (_ : Semigroup S) (I : Set S) (hI : IsTwoSidedIdeal I),
        Nontrivial (ReesQuotient hI) ∧ Finite (ReesQuotient hI) ∧
          Nat.card (ReesQuotient hI) = 3 := by
  let I : Set (Multiplicative ℕ) := {x | 2 ≤ Multiplicative.toAdd x}
  have hI : IsTwoSidedIdeal I :=
    ⟨fun s _ h ↦ h.trans (Nat.le_add_left _ _), fun _ s h ↦ h.trans (Nat.le_add_right _ _)⟩
  have hne : I.Nonempty := ⟨Multiplicative.ofAdd 2, show (2 : ℕ) ≤ 2 from le_rfl⟩
  let e : Bool ≃ (Iᶜ : Set (Multiplicative ℕ)) :=
    ⟨fun b ↦ ⟨Multiplicative.ofAdd (if b then 1 else 0), by cases b <;> simp [I]⟩,
     fun x ↦ Multiplicative.toAdd x.val == 1, fun b ↦ by cases b <;> rfl,
     fun ⟨x, hx⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
       simp only [Set.mem_compl_iff, I, Set.mem_ofPred_eq, not_le] at hx
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hx) with h | h <;> simp [h]))⟩
  have hfin : (Iᶜ : Set (Multiplicative ℕ)).Finite := have := Finite.of_equiv Bool e; Set.toFinite _
  refine ⟨⟨⟨fun _ _ h ↦ by simp [Set.mem_singleton_iff.mp h],
      fun _ _ h ↦ by simp [Set.mem_singleton_iff.mp h]⟩, fun h ↦ by
      have h2 : (2 : ℤ) * 1 ∈ ({(1 : ℤ)} : Set ℤ) := h.1 2 _ rfl; simp at h2⟩,
    Multiplicative ℕ, inferInstance, I, hI,
    ⟨⟨reesMk _ (Multiplicative.ofAdd 0), reesZero _ hne, fun h ↦ by
      have h0 : 2 ≤ (0 : ℕ) := (reesMk_eq_reesZero_iff hne).mp h; omega⟩⟩,
    finite_reesQuotient_of_compl_finite hI hfin, ?_⟩
  rw [nat_card_reesQuotient_eq_compl_add_one hI hne hfin, ← Nat.card_congr e]; simp

/-- `[Nontrivial]` separation witnesses for decomposability, null/nilpotent semigroups, ideal
extensions by null semigroups, and bands. -/
theorem exists_nontrivial_nilpotent_and_band_witnesses :
    (IsIndecomposable (FinMonogenic.gen : FinMonogenic 2 1) ∧
        IsDecomposable ((FinMonogenic.gen : FinMonogenic 2 1) * FinMonogenic.gen)) ∧
      (IsNullSemigroup (FinMonogenic 2 1) ∧ Nontrivial (FinMonogenic 2 1) ∧
        IsNilpotentOfClass (FinMonogenic 3 1) 3 ∧ ¬ IsNullSemigroup (FinMonogenic 3 1) ∧
        ¬ IsNilpotentSemigroup (LeftZeroSemigroup Bool) ∧
        IsIdealExtensionByNull (FinMonogenic 2 1) ({FinMonogenic.gen * FinMonogenic.gen} :
          Set (FinMonogenic 2 1)) ∧ ¬ IsIdealExtensionByNull ℤ ({(0 : ℤ)} : Set ℤ)) ∧
      (IsRectangularBand (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) ∧
        ¬ IsLeftZeroSemigroup (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) ∧
        ¬ IsRightZeroSemigroup (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) ∧
        IsBand (ZMod 2) ∧ HasUniqueInverses (ZMod 2) ∧ ¬ IsRectangularBand (ZMod 2) ∧
        ¬ IsBand (FinMonogenic 2 1)) := by
  have hzmod : IsBand (ZMod 2) := fun x ↦ by revert x; decide
  refine ⟨⟨fun ⟨_, _, hab⟩ ↦ by
      have hv := congrArg (fun u : FinMonogenic 2 1 ↦ u.val.val) hab
      simp only [val_mul_finMonogenic_one, FinMonogenic.val_gen, PNat.val_ofNat] at hv; omega,
      ⟨FinMonogenic.gen, FinMonogenic.gen, rfl⟩⟩,
    ⟨isNullSemigroup_finMonogenic_two_one, nontrivial_finMonogenic_two_one,
      isNilpotentOfClass_finMonogenic_one 3, fun ⟨_, hz⟩ ↦ ?_, fun ⟨_, hNk⟩ ↦ ?_, ?_, fun h ↦ ?_⟩,
    isRectangularBand_prod (LeftZeroSemigroup.isLeftZeroSemigroup Bool)
      (RightZeroSemigroup.isRightZeroSemigroup Bool),
    fun hL ↦ absurd (congrArg (fun p : LeftZeroSemigroup Bool × RightZeroSemigroup Bool ↦ p.2.val)
      (hL (⟨true⟩, ⟨true⟩) (⟨false⟩, ⟨false⟩))) (by decide),
    fun hR ↦ absurd (congrArg (fun p : LeftZeroSemigroup Bool × RightZeroSemigroup Bool ↦ p.1.val)
      (hR (⟨true⟩, ⟨true⟩) (⟨false⟩, ⟨false⟩))) (by decide),
    hzmod, hzmod.comm_iff_hasUniqueInverses.mp mul_comm,
    fun h ↦ by have h1 : (1 : ZMod 2) * 0 * 1 = 1 := h 1 0; revert h1; decide, fun h ↦ by
      have hv := congrArg (fun u : FinMonogenic 2 1 ↦ u.val.val) (h FinMonogenic.gen)
      simp only [val_mul_finMonogenic_one, FinMonogenic.val_gen, PNat.val_ofNat] at hv; omega⟩
  · have hv := congrArg (fun u : FinMonogenic 3 1 ↦ u.val.val)
      ((hz FinMonogenic.gen FinMonogenic.gen).trans
        (hz (FinMonogenic.gen * FinMonogenic.gen) FinMonogenic.gen).symm)
    simp only [val_mul_finMonogenic_one, FinMonogenic.val_gen, PNat.val_ofNat] at hv; omega
  · obtain ⟨z, hz, _⟩ := hNk.existsUnique_isZeroElem
    have htf : (⟨true⟩ : LeftZeroSemigroup Bool) = ⟨false⟩ :=
      ((hNk.isIdempotentElem_iff_eq_of_isZeroElem hz).mp (LeftZeroSemigroup.mul_eq _ _)).trans
        ((hNk.isIdempotentElem_iff_eq_of_isZeroElem hz).mp (LeftZeroSemigroup.mul_eq _ _)).symm
    exact absurd (congrArg LeftZeroSemigroup.val htf) (by decide)
  · obtain ⟨_, hz⟩ := isNullSemigroup_finMonogenic_two_one
    have hm : ∀ x y : FinMonogenic 2 1, x * y = FinMonogenic.gen * FinMonogenic.gen :=
      fun x y ↦ (hz x y).trans (hz FinMonogenic.gen FinMonogenic.gen).symm
    exact (isIdealExtensionByNull_iff_of_nonempty ⟨_, rfl⟩).mpr
      ⟨⟨fun s x _ ↦ hm s x, fun x s _ ↦ hm x s⟩, fun x y ↦ hm x y⟩
  · have h1 := ((isIdealExtensionByNull_iff_of_nonempty ⟨(0 : ℤ), rfl⟩).mp h).2 1 1; simp at h1
end NontrivialWitnesses

end Semigroup
