module

public import PaperLib.ModelTheory.Geometric.DifferenceField.Casorati
public import PaperLib.ModelTheory.Geometric.DifferenceField.InversiveHull

/-!
# Difference Ideals, Reflexive Closures, and Perfect Difference Ideals

This module develops the ideal-theoretic foundations of difference algebra over canonical ring
endomorphisms `σ : R →+* R`, covering difference ideals (`Ideal.IsDifference`), difference spans
(`Ideal.differenceSpan`), difference submonoids (`Submonoid.IsDifference`), induced endomorphisms on
quotients (`Ideal.Quotient.differenceEndo`) and localizations (`Localization.differenceEndo`),
reflexive difference ideals (`Ideal.IsReflexiveDifference`), reflexive closures
(`Ideal.reflexiveClosure`), extended ideals (`Ideal.inversiveHullIdeal`) in `σ.InversiveHull`,
perfect difference ideals (`Ideal.IsPerfectDifference`), and nontrivial separation witnesses on
$\mathbb{Q}[X]$ and $\mathbb{Q} \times \mathbb{Q}$.

## Main declarations

- `Ideal.IsDifference`, `Ideal.differenceSpan`, `Submonoid.IsDifference`: difference ideals,
  difference span closure operator, and difference multiplicative submonoids.
- `Ideal.Quotient.differenceEndo`, `Localization.differenceEndo`: induced difference endomorphisms
  on quotient rings and localizations.
- `Ideal.IsReflexiveDifference`, `Ideal.reflexiveClosure`, `Ideal.inversiveHullIdeal`,
  `Ideal.comap_toInversiveHull_inversiveHullIdeal`,
  `RingHom.ker_toInversiveHull_eq_reflexiveClosure_bot`: reflexive difference ideals, reflexive
  closure, inversive hull extension, and contraction/kernel identities.
- `Ideal.IsPerfectDifference`, `Ideal.isPerfectDifference_of_isPrime`,
  `Ideal.isPerfectDifference_bot_of_injective`,
  `Ideal.Quotient.isPerfectDifference_bot_differenceEndo_iff`: perfect difference ideals, prime and
  domain criteria, and quotient characterization.

## References

* Alexander Mikhailov, *Finite dimensional reductions of integrable differential-difference
  equations*, arXiv:2609.13769 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Difference multiplicative submonoids -/

namespace Submonoid

section Semiring

variable {R : Type*} [Semiring R]

/-- A multiplicative submonoid $S \subseteq R$ of a semiring is a difference submonoid with respect
to a ring endomorphism $\sigma : R \to R$ if $\sigma(s) \in S$ for every $s \in S$. -/
def IsDifference (S : Submonoid R) (σ : R →+* R) : Prop :=
  ∀ ⦃s : R⦄, s ∈ S → σ s ∈ S

/-- Definitional equality for `Submonoid.IsDifference`. -/
theorem isDifference_def (S : Submonoid R) (σ : R →+* R) :
    S.IsDifference σ = ∀ ⦃s : R⦄, s ∈ S → σ s ∈ S :=
  rfl

@[simp, grind =]
theorem isDifference_iff {S : Submonoid R} {σ : R →+* R} :
    S.IsDifference σ ↔ ∀ ⦃s : R⦄, s ∈ S → σ s ∈ S :=
  Iff.rfl

/-- Applying $\sigma$ preserves membership in a difference submonoid. -/
theorem IsDifference.apply_mem {S : Submonoid R} {σ : R →+* R} (hS : S.IsDifference σ) {s : R}
    (hs : s ∈ S) : σ s ∈ S :=
  hS hs

/-- A difference submonoid is closed under all iterates $\sigma^n$ ($n \in \mathbb{N}$). -/
theorem IsDifference.iterate_mem {S : Submonoid R} {σ : R →+* R} (hS : S.IsDifference σ)
    {s : R} (hs : s ∈ S) (n : ℕ) : (σ^[n]) s ∈ S := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS ih

/-- A submonoid $S$ is $\sigma$-difference if and only if $S \le S.\mathrm{comap}\,\sigma$. -/
theorem isDifference_iff_le_comap {S : Submonoid R} {σ : R →+* R} :
    S.IsDifference σ ↔ S ≤ S.comap σ :=
  Iff.rfl

/-- The top submonoid $\top$ is a difference submonoid for every endomorphism $\sigma$. -/
theorem isDifference_top (σ : R →+* R) : (⊤ : Submonoid R).IsDifference σ :=
  fun _ _ ↦ trivial

end Semiring

end Submonoid

/-! ### Difference ideals, lattice closure, and difference span -/

namespace Ideal

section Semiring

variable {R : Type*} [Semiring R]

/-- A left ideal $I$ of a semiring $R$ is a difference ideal with respect to a ring endomorphism
$\sigma : R \to R$ if $\sigma(a) \in I$ for every $a \in I$. -/
def IsDifference (I : Ideal R) (σ : R →+* R) : Prop :=
  ∀ ⦃a : R⦄, a ∈ I → σ a ∈ I

/-- Definitional equality for `Ideal.IsDifference`. -/
theorem isDifference_def (I : Ideal R) (σ : R →+* R) :
    I.IsDifference σ = ∀ ⦃a : R⦄, a ∈ I → σ a ∈ I :=
  rfl

@[simp, grind =]
theorem isDifference_iff {I : Ideal R} {σ : R →+* R} :
    I.IsDifference σ ↔ ∀ ⦃a : R⦄, a ∈ I → σ a ∈ I :=
  Iff.rfl

/-- Applying $\sigma$ preserves membership in a difference ideal. -/
theorem IsDifference.apply_mem {I : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ) {a : R}
    (ha : a ∈ I) : σ a ∈ I :=
  hI ha

/-- An ideal $I$ is a $\sigma$-difference ideal if and only if $I \le I.\mathrm{comap}\,\sigma$. -/
theorem isDifference_iff_le_comap {I : Ideal R} {σ : R →+* R} :
    I.IsDifference σ ↔ I ≤ I.comap σ :=
  Iff.rfl

/-- An ideal $I$ is a $\sigma$-difference ideal if and only if $I.\mathrm{map}\,\sigma \le I$. -/
theorem isDifference_iff_map_le {I : Ideal R} {σ : R →+* R} :
    I.IsDifference σ ↔ I.map σ ≤ I := by
  rw [Ideal.map_le_iff_le_comap, isDifference_iff_le_comap]

/-- A difference ideal is closed under all iterates $\sigma^n$ ($n \in \mathbb{N}$). -/
theorem IsDifference.iterate_mem {I : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ) {a : R}
    (ha : a ∈ I) (n : ℕ) : (σ^[n]) a ∈ I := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hI ih

/-- The zero ideal $\bot$ is a difference ideal for every endomorphism $\sigma$. -/
theorem isDifference_bot (σ : R →+* R) : (⊥ : Ideal R).IsDifference σ := by
  rintro a ha
  simp [Ideal.mem_bot.mp ha]

/-- The unit ideal $\top$ is a difference ideal for every endomorphism $\sigma$. -/
theorem isDifference_top (σ : R →+* R) : (⊤ : Ideal R).IsDifference σ :=
  fun _ _ ↦ trivial

/-- The kernel $\ker(\sigma)$ of a ring endomorphism $\sigma : R \to R$ is a $\sigma$-difference
ideal. -/
theorem isDifference_ker_self (σ : R →+* R) : (RingHom.ker σ).IsDifference σ := by
  rintro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [ha, map_zero]

/-- Binary intersection of difference ideals is a difference ideal. -/
theorem IsDifference.inf {I J : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ)
    (hJ : J.IsDifference σ) : (I ⊓ J).IsDifference σ :=
  fun _ ha ↦ ⟨hI ha.1, hJ ha.2⟩

/-- Arbitrary infimum of difference ideals is a difference ideal. -/
theorem IsDifference.sInf {𝒜 : Set (Ideal R)} {σ : R →+* R}
    (h𝒜 : ∀ I ∈ 𝒜, I.IsDifference σ) : (sInf 𝒜).IsDifference σ := by
  intro a ha
  rw [Submodule.mem_sInf] at ha ⊢
  exact fun I hI ↦ h𝒜 I hI (ha I hI)

/-- Indexed infimum of difference ideals is a difference ideal. -/
theorem IsDifference.iInf {ι : Sort*} {I : ι → Ideal R} {σ : R →+* R}
    (hI : ∀ i, (I i).IsDifference σ) : (⨅ i, I i).IsDifference σ := by
  intro a ha
  rw [Submodule.mem_iInf] at ha ⊢
  exact fun i ↦ hI i (ha i)

/-- Binary sum (supremum) of difference ideals is a difference ideal. -/
theorem IsDifference.sup {I J : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ)
    (hJ : J.IsDifference σ) : (I ⊔ J).IsDifference σ := by
  rw [isDifference_iff_le_comap] at hI hJ ⊢
  exact sup_le (hI.trans (Ideal.comap_mono le_sup_left))
    (hJ.trans (Ideal.comap_mono le_sup_right))

/-- Arbitrary supremum of difference ideals is a difference ideal. -/
theorem IsDifference.sSup {𝒜 : Set (Ideal R)} {σ : R →+* R}
    (h𝒜 : ∀ I ∈ 𝒜, I.IsDifference σ) : (sSup 𝒜).IsDifference σ := by
  rw [isDifference_iff_le_comap]
  exact sSup_le fun I hI ↦
    (isDifference_iff_le_comap.mp (h𝒜 I hI)).trans (Ideal.comap_mono (le_sSup hI))

/-- Indexed supremum of difference ideals is a difference ideal. -/
theorem IsDifference.iSup {ι : Sort*} {I : ι → Ideal R} {σ : R →+* R}
    (hI : ∀ i, (I i).IsDifference σ) : (⨆ i, I i).IsDifference σ := by
  rw [isDifference_iff_le_comap]
  exact iSup_le fun i ↦
    (isDifference_iff_le_comap.mp (hI i)).trans (Ideal.comap_mono (le_iSup I i))

/-- Contraction of a $\tau$-difference ideal along a difference homomorphism $\varphi : R \to S$
satisfying $\varphi \circ \sigma = \tau \circ \varphi$ is a $\sigma$-difference ideal. -/
theorem IsDifference.comap {S : Type*} [Semiring S] {σ : R →+* R} {τ : S →+* S} {φ : R →+* S}
    {J : Ideal S} (hJ : J.IsDifference τ) (hφ : φ.comp σ = τ.comp φ) :
    (J.comap φ).IsDifference σ := by
  intro a ha
  rw [Ideal.mem_comap] at ha ⊢
  have hcomp : φ (σ a) = τ (φ a) := RingHom.congr_fun hφ a
  rw [hcomp]
  exact hJ ha

/-- Extension of a $\sigma$-difference ideal along a surjective difference ring homomorphism
$\varphi : R \to S$ satisfying $\varphi \circ \sigma = \tau \circ \varphi$ is a $\tau$-difference
ideal. -/
theorem IsDifference.map_of_surjective {S : Type*} [Semiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} {I : Ideal R} (hI : I.IsDifference σ) (hsurj : Function.Surjective φ)
    (hφ : φ.comp σ = τ.comp φ) : (I.map φ).IsDifference τ := by
  rw [isDifference_iff_map_le, Ideal.map_map, ← hφ, ← Ideal.map_map]
  have hle : (I.map σ).map φ ≤ I.map φ := Ideal.map_mono (isDifference_iff_map_le.mp hI)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hy
  exact hle (Ideal.mem_map_of_mem φ hx)

/-- The difference ideal generated by a subset $s \subseteq R$ under a ring endomorphism
$\sigma : R \to R$, defined as the ordinary ideal span of all iterates $\sigma^n(x)$ for
$x \in s$ and $n \in \mathbb{N}$. -/
def differenceSpan (σ : R →+* R) (s : Set R) : Ideal R :=
  Ideal.span {y : R | ∃ (n : ℕ) (x : R), x ∈ s ∧ (σ^[n]) x = y}

/-- Definitional equality for `Ideal.differenceSpan`. -/
theorem differenceSpan_def (σ : R →+* R) (s : Set R) :
    differenceSpan σ s = Ideal.span {y : R | ∃ (n : ℕ) (x : R), x ∈ s ∧ (σ^[n]) x = y} :=
  rfl

/-- Every generator $x \in s$ belongs to `Ideal.differenceSpan σ s`. -/
theorem subset_differenceSpan (σ : R →+* R) (s : Set R) :
    s ⊆ differenceSpan σ s :=
  fun x hx ↦ Ideal.subset_span ⟨0, x, hx, rfl⟩

/-- Every iterate $\sigma^n(x)$ of an element $x \in s$ belongs to `Ideal.differenceSpan σ s`. -/
theorem iterate_mem_differenceSpan (σ : R →+* R) {s : Set R} {x : R} (hx : x ∈ s) (n : ℕ) :
    (σ^[n]) x ∈ differenceSpan σ s :=
  Ideal.subset_span ⟨n, x, hx, rfl⟩

/-- `Ideal.differenceSpan σ s` is a $\sigma$-difference ideal. -/
theorem isDifference_differenceSpan (σ : R →+* R) (s : Set R) :
    (differenceSpan σ s).IsDifference σ := by
  rw [isDifference_iff_le_comap, differenceSpan_def, Ideal.span_le]
  rintro _ ⟨n, x, hx, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, ← Function.iterate_succ_apply' (f := σ)]
  exact iterate_mem_differenceSpan σ hx (n + 1)

/-- Galois connection property of `Ideal.differenceSpan`: for any $\sigma$-difference ideal $I$,
`differenceSpan σ s ≤ I` if and only if $s \subseteq I$. -/
theorem differenceSpan_le_iff {σ : R →+* R} {s : Set R} {I : Ideal R} (hI : I.IsDifference σ) :
    differenceSpan σ s ≤ I ↔ s ⊆ I := by
  refine ⟨fun h ↦ (subset_differenceSpan σ s).trans h, fun hs ↦ ?_⟩
  rw [differenceSpan_def, Ideal.span_le]
  rintro _ ⟨n, x, hx, rfl⟩
  exact hI.iterate_mem (hs hx) n

/-- `Ideal.differenceSpan σ` is monotone with respect to set inclusion. -/
theorem differenceSpan_mono (σ : R →+* R) {s t : Set R} (hst : s ⊆ t) :
    differenceSpan σ s ≤ differenceSpan σ t :=
  (differenceSpan_le_iff (isDifference_differenceSpan σ t)).mpr
    (hst.trans (subset_differenceSpan σ t))

/-- The difference span of the underlying set of a difference ideal $I$ equals $I$. -/
theorem differenceSpan_eq_self {σ : R →+* R} {I : Ideal R} (hI : I.IsDifference σ) :
    differenceSpan σ (I : Set R) = I :=
  le_antisymm ((differenceSpan_le_iff hI).mpr Set.Subset.rfl) (subset_differenceSpan σ I)

/-- Idempotence of `Ideal.differenceSpan`. -/
@[simp]
theorem differenceSpan_idem (σ : R →+* R) (s : Set R) :
    differenceSpan σ (differenceSpan σ s : Set R) = differenceSpan σ s :=
  differenceSpan_eq_self (isDifference_differenceSpan σ s)

/-- The difference span of the empty set is the zero ideal $\bot$. -/
@[simp]
theorem differenceSpan_empty (σ : R →+* R) :
    differenceSpan σ (∅ : Set R) = ⊥ := by
  rw [eq_bot_iff]
  exact (differenceSpan_le_iff (isDifference_bot σ)).mpr (Set.empty_subset _)

/-- `Ideal.differenceSpan σ` sends binary set unions to ideal suprema. -/
theorem differenceSpan_union (σ : R →+* R) (s t : Set R) :
    differenceSpan σ (s ∪ t) = differenceSpan σ s ⊔ differenceSpan σ t := by
  refine le_antisymm ?_ (sup_le (differenceSpan_mono σ Set.subset_union_left)
    (differenceSpan_mono σ Set.subset_union_right))
  rw [differenceSpan_le_iff
    ((isDifference_differenceSpan σ s).sup (isDifference_differenceSpan σ t))]
  exact Set.union_subset
    ((subset_differenceSpan σ s).trans (le_sup_left : differenceSpan σ s ≤ _))
    ((subset_differenceSpan σ t).trans (le_sup_right : differenceSpan σ t ≤ _))

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The principal ideal generated by a $\sigma$-fixed element $c \in R$ in a commutative semiring is
a $\sigma$-difference ideal. -/
theorem isDifference_span_singleton_of_eq {σ : R →+* R} {c : R} (hc : σ c = c) :
    (Ideal.span {c}).IsDifference σ := by
  intro a ha
  rw [Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨r, rfl⟩ := ha
  exact ⟨σ r, by rw [map_mul, hc]⟩

/-- Product of two difference ideals in a commutative semiring is a difference ideal. -/
theorem IsDifference.mul {I J : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ)
    (hJ : J.IsDifference σ) : (I * J).IsDifference σ := by
  rw [isDifference_iff_le_comap, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul (hI ha) (hJ hb)

/-- Every natural power $I^n$ of a difference ideal $I$ in a commutative semiring is a difference
ideal. -/
theorem IsDifference.pow {I : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ) (n : ℕ) :
    (I ^ n).IsDifference σ := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact isDifference_top σ
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hI

/-- The radical $\sqrt{I}$ of a difference ideal $I$ in a commutative semiring is a difference
ideal. -/
theorem IsDifference.radical {I : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ) :
    I.radical.IsDifference σ := by
  intro a ha
  rw [Ideal.mem_radical_iff] at ha ⊢
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact hI hn

end CommSemiring

/-! ### Quotient difference endomorphisms -/

namespace Quotient

section CommRing

variable {R : Type*} [CommRing R]

/-- The induced ring endomorphism $\bar{\sigma} : R / I \to R / I$ on the quotient by a
$\sigma$-difference ideal $I$, satisfying $\bar{\sigma}(a + I) = \sigma(a) + I$. -/
def differenceEndo (σ : R →+* R) {I : Ideal R} (hI : I.IsDifference σ) :
    (R ⧸ I) →+* (R ⧸ I) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp σ) fun _ ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI ha)

/-- Definitional equality for `Ideal.Quotient.differenceEndo`. -/
theorem differenceEndo_def (σ : R →+* R) {I : Ideal R} (hI : I.IsDifference σ) :
    differenceEndo σ hI =
      Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp σ) fun _ ha ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (hI ha) :=
  rfl

@[simp, grind =]
theorem differenceEndo_mk (σ : R →+* R) {I : Ideal R} (hI : I.IsDifference σ) (a : R) :
    differenceEndo σ hI (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (σ a) :=
  rfl

/-- `Ideal.Quotient.mk I` intertwines $\sigma$ on $R$ with `differenceEndo σ hI` on $R / I$. -/
theorem differenceEndo_comp_mk (σ : R →+* R) {I : Ideal R} (hI : I.IsDifference σ) :
    (differenceEndo σ hI).comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk I).comp σ :=
  rfl

/-- Iterating `differenceEndo σ hI` on a residue class applies $\sigma^n$ to its representative. -/
theorem differenceEndo_iterate_mk (σ : R →+* R) {I : Ideal R} (hI : I.IsDifference σ)
    (n : ℕ) (a : R) :
    ((differenceEndo σ hI)^[n]) (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I ((σ^[n]) a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, differenceEndo_mk, ih, ← Function.iterate_succ_apply]

/-- Quotient correspondence for difference ideals: for a $\sigma$-difference ideal $I$ and any ideal
$J$ of $R / I$, the preimage $J.\mathrm{comap}\,(\mathrm{mk}\,I)$ is $\sigma$-difference if and only
if $J$ is `differenceEndo σ hI`-difference. -/
theorem isDifference_comap_mk_iff {σ : R →+* R} {I : Ideal R} (hI : I.IsDifference σ)
    (J : Ideal (R ⧸ I)) :
    (J.comap (Ideal.Quotient.mk I)).IsDifference σ ↔
      J.IsDifference (differenceEndo σ hI) := by
  refine ⟨fun h x hx ↦ ?_, fun hJ ↦ hJ.comap (differenceEndo_comp_mk σ hI).symm⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact h hx

end CommRing

end Quotient

end Ideal

/-! ### Localization difference endomorphisms -/

namespace Localization

section CommRing

variable {R : Type*} [CommRing R]

/-- The induced ring endomorphism $\sigma_S : S^{-1}R \to S^{-1}R$ on the localization at a
$\sigma$-difference multiplicative submonoid $S \subseteq R$, sending $r / s$ to
$\sigma(r) / \sigma(s)$. -/
noncomputable def differenceEndo (σ : R →+* R) {S : Submonoid R} (hS : S.IsDifference σ) :
    Localization S →+* Localization S :=
  IsLocalization.lift (M := S) (g := (algebraMap R (Localization S)).comp σ)
    fun s ↦ IsLocalization.map_units (Localization S) ⟨σ s, hS.apply_mem s.property⟩

/-- Definitional equality for `Localization.differenceEndo`. -/
theorem differenceEndo_def (σ : R →+* R) {S : Submonoid R} (hS : S.IsDifference σ) :
    differenceEndo σ hS =
      IsLocalization.lift (M := S) (g := (algebraMap R (Localization S)).comp σ)
        fun s ↦ IsLocalization.map_units (Localization S) ⟨σ s, hS.apply_mem s.property⟩ :=
  rfl

@[simp, grind =]
theorem differenceEndo_mk (σ : R →+* R) {S : Submonoid R} (hS : S.IsDifference σ)
    (r : R) (s : S) :
    differenceEndo σ hS (Localization.mk r s) =
        Localization.mk (σ r) ⟨σ s, hS.apply_mem s.property⟩ := by
  rw [differenceEndo_def, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec,
    RingHom.comp_apply, RingHom.comp_apply]
  exact (IsLocalization.mk'_spec' (Localization S) (σ r) ⟨σ s, hS.apply_mem s.property⟩).symm

/-- `Localization.differenceEndo` commutes with `algebraMap R (Localization S)`. -/
@[simp]
theorem differenceEndo_algebraMap (σ : R →+* R) {S : Submonoid R} (hS : S.IsDifference σ)
    (r : R) :
    differenceEndo σ hS (algebraMap R (Localization S) r) =
      algebraMap R (Localization S) (σ r) :=
  IsLocalization.lift_eq _ r

/-- Homomorphism-level intertwining of `Localization.differenceEndo` with `algebraMap`. -/
theorem differenceEndo_comp_algebraMap (σ : R →+* R) {S : Submonoid R} (hS : S.IsDifference σ) :
    (differenceEndo σ hS).comp (algebraMap R (Localization S)) =
      (algebraMap R (Localization S)).comp σ :=
  IsLocalization.lift_comp _

end CommRing

end Localization

/-! ### Reflexive difference ideals, reflexive closures, and inversive hull extensions -/

namespace Ideal

section ReflexiveSemiring

variable {R : Type*} [Semiring R]

/-- An ideal $I$ of a semiring $R$ is a reflexive difference ideal with respect to
$\sigma : R \to R$ if $a \in I \iff \sigma(a) \in I$ for every $a \in R$. -/
def IsReflexiveDifference (I : Ideal R) (σ : R →+* R) : Prop :=
  ∀ ⦃a : R⦄, a ∈ I ↔ σ a ∈ I

/-- Definitional equality for `Ideal.IsReflexiveDifference`. -/
theorem isReflexiveDifference_def (I : Ideal R) (σ : R →+* R) :
    I.IsReflexiveDifference σ = ∀ ⦃a : R⦄, a ∈ I ↔ σ a ∈ I :=
  rfl

@[simp, grind =]
theorem isReflexiveDifference_iff {I : Ideal R} {σ : R →+* R} :
    I.IsReflexiveDifference σ ↔ ∀ ⦃a : R⦄, a ∈ I ↔ σ a ∈ I :=
  Iff.rfl

/-- An ideal $I$ is a reflexive $\sigma$-difference ideal if and only if
$I.\mathrm{comap}\,\sigma = I$. -/
theorem isReflexiveDifference_iff_comap_eq {I : Ideal R} {σ : R →+* R} :
    I.IsReflexiveDifference σ ↔ I.comap σ = I := by
  rw [SetLike.ext_iff]
  exact ⟨fun h a ↦ (h (a := a)).symm, fun h a ↦ (h a).symm⟩

/-- Every reflexive difference ideal is a difference ideal. -/
theorem IsReflexiveDifference.isDifference {I : Ideal R} {σ : R →+* R}
    (hI : I.IsReflexiveDifference σ) : I.IsDifference σ :=
  fun _ ha ↦ (@hI _).mp ha

/-- For a reflexive difference ideal $I$, $\sigma^n(a) \in I \iff a \in I$ for all
$n \in \mathbb{N}$. -/
theorem IsReflexiveDifference.iterate_mem_iff {I : Ideal R} {σ : R →+* R}
    (hI : I.IsReflexiveDifference σ) {a : R} (n : ℕ) :
    (σ^[n]) a ∈ I ↔ a ∈ I := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    exact (@hI a).symm

/-- The unit ideal $\top$ is a reflexive difference ideal for every endomorphism $\sigma$. -/
theorem isReflexiveDifference_top (σ : R →+* R) : (⊤ : Ideal R).IsReflexiveDifference σ :=
  fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- The reflexive closure $I^{\mathrm{ref}} = \{a \in R \mid \exists n \in \mathbb{N},\,
\sigma^n(a) \in I\}$ of a $\sigma$-difference ideal $I$ in a semiring $R$. -/
def reflexiveClosure (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) : Ideal R where
  carrier := {a : R | ∃ n : ℕ, (σ^[n]) a ∈ I}
  add_mem' {a b} := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [iterate_map_add]
    have ha : (σ^[m + n]) a ∈ I := by
      rw [Nat.add_comm m n, Function.iterate_add_apply]
      exact hI.iterate_mem hm n
    have hb : (σ^[m + n]) b ∈ I := by
      rw [Function.iterate_add_apply]
      exact hI.iterate_mem hn m
    exact I.add_mem ha hb
  zero_mem' := ⟨0, I.zero_mem⟩
  smul_mem' r {a} := by
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (σ^[n]) (r * a) ∈ I
    rw [iterate_map_mul]
    exact I.mul_mem_left ((σ^[n]) r) hn

/-- Underlying carrier characterization of `Ideal.reflexiveClosure`. -/
theorem reflexiveClosure_def (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) :
    (I.reflexiveClosure σ hI : Set R) = {a : R | ∃ n : ℕ, (σ^[n]) a ∈ I} :=
  rfl

@[simp, grind =]
theorem mem_reflexiveClosure_iff (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) {a : R} :
    a ∈ I.reflexiveClosure σ hI ↔ ∃ n : ℕ, (σ^[n]) a ∈ I :=
  Iff.rfl

/-- Every difference ideal is contained in its reflexive closure. -/
theorem le_reflexiveClosure (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) :
    I ≤ I.reflexiveClosure σ hI :=
  fun _ ha ↦ ⟨0, ha⟩

/-- The reflexive closure `I.reflexiveClosure σ hI` is a reflexive $\sigma$-difference ideal. -/
theorem isReflexiveDifference_reflexiveClosure (I : Ideal R) (σ : R →+* R)
    (hI : I.IsDifference σ) : (I.reflexiveClosure σ hI).IsReflexiveDifference σ := by
  intro a
  simp only [mem_reflexiveClosure_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hI hn
  · rwa [Function.iterate_succ_apply]

/-- Universal property of `Ideal.reflexiveClosure`: for any reflexive $\sigma$-difference ideal $J$,
`I.reflexiveClosure σ hI ≤ J` if and only if $I \le J$. -/
theorem reflexiveClosure_le_iff {I J : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ)
    (hJ : J.IsReflexiveDifference σ) :
    I.reflexiveClosure σ hI ≤ J ↔ I ≤ J := by
  refine ⟨fun h ↦ (I.le_reflexiveClosure σ hI).trans h, fun hle a ha ↦ ?_⟩
  obtain ⟨n, hn⟩ := (I.mem_reflexiveClosure_iff σ hI).mp ha
  exact (hJ.iterate_mem_iff n).mp (hle hn)

/-- A difference ideal $I$ equals its reflexive closure if and only if $I$ is reflexive. -/
theorem reflexiveClosure_eq_self_iff {I : Ideal R} {σ : R →+* R} (hI : I.IsDifference σ) :
    I.reflexiveClosure σ hI = I ↔ I.IsReflexiveDifference σ := by
  refine ⟨fun heq ↦ heq ▸ I.isReflexiveDifference_reflexiveClosure σ hI, fun hrefl ↦ ?_⟩
  exact le_antisymm ((reflexiveClosure_le_iff hI hrefl).mpr le_rfl)
    (I.le_reflexiveClosure σ hI)

end ReflexiveSemiring

namespace Quotient

section CommRing

variable {R : Type*} [CommRing R]

/-- On the quotient $R / I$ by a $\sigma$-difference ideal $I$, the induced endomorphism
`Ideal.Quotient.differenceEndo σ hI` is injective if and only if $I$ is reflexive. -/
theorem injective_differenceEndo_iff {σ : R →+* R} {I : Ideal R} (hI : I.IsDifference σ) :
    Function.Injective (differenceEndo σ hI) ↔ I.IsReflexiveDifference σ := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hinj a ↦ ⟨fun ha ↦ hI ha, fun hσa ↦ ?_⟩, fun hrefl x hx ↦ ?_⟩
  · have h0 : differenceEndo σ hI (Ideal.Quotient.mk I a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hσa
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj _ h0)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hσa : σ a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((@hrefl a).mpr hσa)

/-- If $\sigma : R \to R$ is surjective and $I$ is a reflexive $\sigma$-difference ideal, then the
induced quotient endomorphism `Ideal.Quotient.differenceEndo σ hI` is inversive. -/
theorem isInversive_differenceEndo_of_surjective {σ : R →+* R} {I : Ideal R}
    (hI : I.IsDifference σ) (hsurj : Function.Surjective σ)
    (hrefl : I.IsReflexiveDifference σ) :
    (differenceEndo σ hI).IsInversive := by
  rw [RingHom.isInversive_iff]
  refine ⟨(injective_differenceEndo_iff hI).mpr hrefl, fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, rfl⟩ := hsurj b
  exact ⟨Ideal.Quotient.mk I a, rfl⟩

end CommRing

end Quotient

section InversiveHullCommRing

variable {R : Type*} [CommRing R]

/-- The extended ideal $I^* = \{\mathrm{mk}\,\sigma\,b\,m \mid b \in I,\, m \in \mathbb{N}\}$ in the
inversive hull `σ.InversiveHull` associated to a $\sigma$-difference ideal $I$ of a commutative
ring $R$. -/
def inversiveHullIdeal (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) :
    Ideal σ.InversiveHull where
  carrier :=
    {x : σ.InversiveHull | ∃ (b : R) (m : ℕ), b ∈ I ∧ RingHom.InversiveHull.mk σ b m = x}
  add_mem' {x y} := by
    rintro ⟨a, m, ha, rfl⟩ ⟨b, n, hb, rfl⟩
    refine ⟨(σ^[n]) a + (σ^[m]) b, m + n,
      I.add_mem (hI.iterate_mem ha n) (hI.iterate_mem hb m),
      (RingHom.InversiveHull.mk_add σ a b m n).symm⟩
  zero_mem' := ⟨0, 0, I.zero_mem, RingHom.InversiveHull.mk_zero σ 0⟩
  smul_mem' c {x} := by
    rintro ⟨b, n, hb, rfl⟩
    obtain ⟨a, m, rfl⟩ := RingHom.InversiveHull.exists_rep c
    exact ⟨(σ^[n]) a * (σ^[m]) b, m + n, I.mul_mem_left ((σ^[n]) a) (hI.iterate_mem hb m),
      (RingHom.InversiveHull.mk_mul σ a b m n).symm⟩

/-- Underlying carrier characterization of `Ideal.inversiveHullIdeal`. -/
theorem inversiveHullIdeal_def (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ) :
    (I.inversiveHullIdeal σ hI : Set σ.InversiveHull) =
      {x : σ.InversiveHull | ∃ (b : R) (m : ℕ), b ∈ I ∧ RingHom.InversiveHull.mk σ b m = x} :=
  rfl

@[simp, grind =]
theorem mem_inversiveHullIdeal_iff (I : Ideal R) (σ : R →+* R) (hI : I.IsDifference σ)
    {x : σ.InversiveHull} :
    x ∈ I.inversiveHullIdeal σ hI ↔
      ∃ (b : R) (m : ℕ), b ∈ I ∧ RingHom.InversiveHull.mk σ b m = x :=
  Iff.rfl

/-- The extended ideal `I.inversiveHullIdeal σ hI` in `σ.InversiveHull` is a reflexive difference
ideal with respect to the canonical automorphism `σ.inversiveHullAut`. -/
theorem isReflexiveDifference_inversiveHullIdeal (I : Ideal R) (σ : R →+* R)
    (hI : I.IsDifference σ) :
    (I.inversiveHullIdeal σ hI).IsReflexiveDifference
      (σ.inversiveHullAut : σ.InversiveHull →+* σ.InversiveHull) := by
  intro x
  simp only [mem_inversiveHullIdeal_iff, RingHom.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, m, hb, rfl⟩
    exact ⟨σ b, m, hI hb, (σ.inversiveHullAut_apply b m).symm⟩
  · rintro ⟨b, m, hb, hmk⟩
    refine ⟨b, m + 1, hb, ?_⟩
    have hsymm := congrArg σ.inversiveHullAut.symm hmk
    simpa only [RingHom.inversiveHullAut_symm_apply, RingEquiv.symm_apply_apply] using hsymm

/-- Contracting the extended ideal `I.inversiveHullIdeal σ hI` along `σ.toInversiveHull` recovers
the reflexive closure `I.reflexiveClosure σ hI`. -/
theorem comap_toInversiveHull_inversiveHullIdeal (I : Ideal R) (σ : R →+* R)
    (hI : I.IsDifference σ) :
    (I.inversiveHullIdeal σ hI).comap σ.toInversiveHull = I.reflexiveClosure σ hI := by
  ext a
  simp only [Ideal.mem_comap, mem_inversiveHullIdeal_iff, RingHom.toInversiveHull_apply,
    RingHom.InversiveHull.mk_eq_mk_iff, mem_reflexiveClosure_iff]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨(σ^[n]) a, n, hn, 0, by simp⟩⟩
  rintro ⟨b, m, hb, k, hk⟩
  refine ⟨m + k, ?_⟩
  have heq : (σ^[m + k]) a = (σ^[k]) b := by simpa only [Nat.zero_add] using hk.symm
  rw [heq]
  exact hI.iterate_mem hb k

end InversiveHullCommRing

end Ideal

namespace RingHom

/-- The kernel of the canonical morphism `σ.toInversiveHull : R →+* σ.InversiveHull` equals the
reflexive closure of the zero ideal $\bot$ under $\sigma$. -/
theorem ker_toInversiveHull_eq_reflexiveClosure_bot {R : Type*} [CommRing R] (σ : R →+* R) :
    RingHom.ker σ.toInversiveHull =
      (⊥ : Ideal R).reflexiveClosure σ (Ideal.isDifference_bot σ) := by
  rw [RingHom.ker_eq_comap_bot, ← (⊥ : Ideal R).comap_toInversiveHull_inversiveHullIdeal σ
    (Ideal.isDifference_bot σ)]
  congr 1
  ext x
  simp only [Ideal.mem_bot, Ideal.mem_inversiveHullIdeal_iff]
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨0, 0, rfl, RingHom.InversiveHull.mk_zero σ 0⟩
  · rintro ⟨b, m, rfl, rfl⟩
    exact RingHom.InversiveHull.mk_zero σ m

end RingHom

/-! ### Perfect difference ideals and the difference ideal hierarchy -/

namespace Ideal

section PerfectCommSemiring

variable {R : Type*} [CommSemiring R]

/-- An ideal $I$ of a commutative semiring $R$ is a perfect difference ideal with respect to
$\sigma : R \to R$ if $I$ is a $\sigma$-difference ideal and whenever a nonempty finite product of
iterates $\prod_{i=0}^{k} \sigma^{e_i}(a)$ lies in $I$, one already has $a \in I$. -/
def IsPerfectDifference (I : Ideal R) (σ : R →+* R) : Prop :=
  I.IsDifference σ ∧ ∀ ⦃a : R⦄ (k : ℕ) (e : Fin (k + 1) → ℕ), (∏ i, (σ^[e i]) a) ∈ I → a ∈ I

/-- Definitional equality for `Ideal.IsPerfectDifference`. -/
theorem isPerfectDifference_def (I : Ideal R) (σ : R →+* R) :
    I.IsPerfectDifference σ =
      (I.IsDifference σ ∧
        ∀ ⦃a : R⦄ (k : ℕ) (e : Fin (k + 1) → ℕ), (∏ i, (σ^[e i]) a) ∈ I → a ∈ I) :=
  rfl

@[simp, grind =]
theorem isPerfectDifference_iff {I : Ideal R} {σ : R →+* R} :
    I.IsPerfectDifference σ ↔
      I.IsDifference σ ∧
        ∀ ⦃a : R⦄ (k : ℕ) (e : Fin (k + 1) → ℕ), (∏ i, (σ^[e i]) a) ∈ I → a ∈ I :=
  Iff.rfl

/-- Every perfect difference ideal is a difference ideal. -/
theorem IsPerfectDifference.isDifference {I : Ideal R} {σ : R →+* R}
    (hI : I.IsPerfectDifference σ) : I.IsDifference σ :=
  hI.1

/-- Every perfect difference ideal is a reflexive difference ideal. -/
theorem IsPerfectDifference.isReflexiveDifference {I : Ideal R} {σ : R →+* R}
    (hI : I.IsPerfectDifference σ) : I.IsReflexiveDifference σ := by
  intro a
  refine ⟨fun ha ↦ hI.1 ha, fun hσa ↦ hI.2 0 (fun _ ↦ 1) ?_⟩
  rw [Fin.prod_univ_one]
  exact hσa

/-- Every perfect difference ideal is a radical ideal. -/
theorem IsPerfectDifference.isRadical {I : Ideal R} {σ : R →+* R}
    (hI : I.IsPerfectDifference σ) : I.IsRadical := by
  intro a ⟨n, hn⟩
  cases n with
  | zero =>
    rw [pow_zero] at hn
    simpa only [mul_one] using Ideal.mul_mem_left I a hn
  | succ k =>
    refine hI.2 k (fun _ ↦ 0) ?_
    simpa only [Function.iterate_zero_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hn

/-- If $I$ is a perfect $\sigma$-difference ideal and $a \cdot \sigma^n(a) \in I$, then
$a \in I$. -/
theorem IsPerfectDifference.mem_of_mul_iterate_mem {I : Ideal R} {σ : R →+* R}
    (hI : I.IsPerfectDifference σ) {a : R} {n : ℕ} (h : a * (σ^[n]) a ∈ I) :
    a ∈ I := by
  refine hI.2 1 ![0, n] ?_
  rw [Fin.prod_univ_two]
  exact h

/-- The unit ideal $\top$ is a perfect difference ideal for every endomorphism $\sigma$. -/
theorem isPerfectDifference_top (σ : R →+* R) : (⊤ : Ideal R).IsPerfectDifference σ :=
  ⟨isDifference_top σ, fun _ _ _ _ ↦ trivial⟩

/-- Binary intersection of perfect difference ideals is a perfect difference ideal. -/
theorem IsPerfectDifference.inf {I J : Ideal R} {σ : R →+* R}
    (hI : I.IsPerfectDifference σ) (hJ : J.IsPerfectDifference σ) :
    (I ⊓ J).IsPerfectDifference σ :=
  ⟨hI.1.inf hJ.1, fun _ k e hp ↦ ⟨hI.2 k e hp.1, hJ.2 k e hp.2⟩⟩

/-- Arbitrary infimum of perfect difference ideals is a perfect difference ideal. -/
theorem IsPerfectDifference.sInf {𝒜 : Set (Ideal R)} {σ : R →+* R}
    (h𝒜 : ∀ I ∈ 𝒜, I.IsPerfectDifference σ) : (sInf 𝒜).IsPerfectDifference σ := by
  refine ⟨IsDifference.sInf fun I hI ↦ (h𝒜 I hI).1, fun a k e hp ↦ ?_⟩
  rw [Submodule.mem_sInf] at hp ⊢
  exact fun I hI ↦ (h𝒜 I hI).2 k e (hp I hI)

/-- Indexed infimum of perfect difference ideals is a perfect difference ideal. -/
theorem IsPerfectDifference.iInf {ι : Sort*} {I : ι → Ideal R} {σ : R →+* R}
    (hI : ∀ i, (I i).IsPerfectDifference σ) : (⨅ i, I i).IsPerfectDifference σ := by
  refine ⟨IsDifference.iInf fun i ↦ (hI i).1, fun a k e hp ↦ ?_⟩
  rw [Submodule.mem_iInf] at hp ⊢
  exact fun i ↦ (hI i).2 k e (hp i)

private lemma map_iterate_of_comp {S : Type*} [Semiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (n : ℕ) (a : R) :
    φ ((σ^[n]) a) = (τ^[n]) (φ a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact RingHom.congr_fun hφ ((σ^[n]) a)

/-- Contraction of a perfect $\tau$-difference ideal along a difference homomorphism
$\varphi : R \to S$ satisfying $\varphi \circ \sigma = \tau \circ \varphi$ is a perfect
$\sigma$-difference ideal. -/
theorem IsPerfectDifference.comap {S : Type*} [CommSemiring S] {σ : R →+* R} {τ : S →+* S}
    {φ : R →+* S} {J : Ideal S} (hJ : J.IsPerfectDifference τ) (hφ : φ.comp σ = τ.comp φ) :
    (J.comap φ).IsPerfectDifference σ := by
  refine ⟨hJ.1.comap hφ, fun a k e hp ↦ ?_⟩
  rw [Ideal.mem_comap, map_prod] at hp
  have hp' : (∏ i, (τ^[e i]) (φ a)) ∈ J := by
    simpa only [map_iterate_of_comp hφ] using hp
  exact hJ.2 k e hp'

/-- Every reflexive prime difference ideal is a perfect difference ideal. -/
theorem isPerfectDifference_of_isPrime {I : Ideal R} {σ : R →+* R} [I.IsPrime]
    (hrefl : I.IsReflexiveDifference σ) : I.IsPerfectDifference σ := by
  refine ⟨hrefl.isDifference, fun a k e hp ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  exact (hrefl.iterate_mem_iff (e i)).mp hi

end PerfectCommSemiring

section PerfectCommRing

variable {R : Type*} [CommRing R]

/-- Over an integral domain $R$ with an injective ring endomorphism $\sigma : R \to R$, the zero
ideal $\bot$ is a perfect difference ideal. -/
theorem isPerfectDifference_bot_of_injective [IsDomain R] {σ : R →+* R}
    (hσ : Function.Injective σ) : (⊥ : Ideal R).IsPerfectDifference σ := by
  refine isPerfectDifference_of_isPrime fun a ↦ ?_
  simp only [Ideal.mem_bot]
  exact ⟨fun ha ↦ by rw [ha, map_zero], fun hσa ↦ hσ (by rw [hσa, map_zero])⟩

/-- Quotient characterization of perfect difference ideals: for a $\sigma$-difference ideal $I$ of a
commutative ring $R$, the zero ideal $\bot$ of $R / I$ is a perfect difference ideal under
`Ideal.Quotient.differenceEndo σ hI` if and only if $I$ is a perfect $\sigma$-difference ideal. -/
theorem Quotient.isPerfectDifference_bot_differenceEndo_iff {σ : R →+* R} {I : Ideal R}
    (hI : I.IsDifference σ) :
    (⊥ : Ideal (R ⧸ I)).IsPerfectDifference (Ideal.Quotient.differenceEndo σ hI) ↔
      I.IsPerfectDifference σ := by
  refine ⟨fun hbot ↦ ?_, fun hperf ↦ ⟨isDifference_bot _, fun x k e hp ↦ ?_⟩⟩
  · have hcomap := hbot.comap (Ideal.Quotient.differenceEndo_comp_mk σ hI).symm
    rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_bot] at hp ⊢
    have hmk : Ideal.Quotient.mk I (∏ i, (σ^[e i]) a) = 0 := by
      rw [map_prod]
      simpa only [Ideal.Quotient.differenceEndo_iterate_mk] using hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hperf.2 k e (Ideal.Quotient.eq_zero_iff_mem.mp hmk))

end PerfectCommRing

/-! ### Nontrivial separation witnesses -/

section SeparationWitnesses

open Polynomial

/-- Under the unit shift $X \mapsto X + 1$ on $\mathbb{Q}[X]$, the principal ideal $(X)$ is not a
difference ideal because $X + 1 \notin (X)$. -/
theorem not_isDifference_span_X_polyRatShiftEndo :
    ¬ (Ideal.span {(X : Polynomial ℚ)}).IsDifference RingHom.polyRatShiftEndo := by
  intro hI
  have hx : RingHom.polyRatShiftEndo X ∈ Ideal.span {(X : Polynomial ℚ)} :=
    hI (Ideal.subset_span rfl)
  rw [RingHom.polyRatShiftEndo_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_X, Ideal.mem_span_singleton] at hx
  obtain ⟨q, hq⟩ := hx
  have hev := congrArg (eval 0) hq
  simp at hev

/-- Under the unit shift $X \mapsto X + 1$ on $\mathbb{Q}[X]$, the zero ideal $\bot$ is a perfect
difference ideal. -/
theorem isPerfectDifference_bot_polyRatShiftEndo :
    (⊥ : Ideal (Polynomial ℚ)).IsPerfectDifference RingHom.polyRatShiftEndo :=
  isPerfectDifference_bot_of_injective RingHom.isInversive_polyRatShiftEndo.injective

/-- Under the squaring endomorphism $X \mapsto X^2$ on $\mathbb{Q}[X]$, the principal ideal $(X^2)$
is a difference ideal because $(X^2)^2 = X^2 \cdot X^2 \in (X^2)$. -/
theorem isDifference_span_X_sq_polyRatSqEndo :
    (Ideal.span {(X ^ 2 : Polynomial ℚ)}).IsDifference RingHom.polyRatSqEndo := by
  intro p hp
  rw [Ideal.mem_span_singleton] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  refine ⟨X ^ 2 * RingHom.polyRatSqEndo q, ?_⟩
  rw [map_mul, RingHom.polyRatSqEndo_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_pow, expand_X]
  ring

private lemma X_notMem_span_X_sq :
    (X : Polynomial ℚ) ∉ Ideal.span {(X ^ 2 : Polynomial ℚ)} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  by_cases hq0 : q = 0
  · simp [hq0] at hq
  · have hdeg := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hq0, natDegree_X_pow, natDegree_X] at hdeg
    omega

/-- Under the squaring endomorphism $X \mapsto X^2$ on $\mathbb{Q}[X]$, the difference ideal $(X^2)$
is not reflexive because $\sigma(X) = X^2 \in (X^2)$ while $X \notin (X^2)$. -/
theorem not_isReflexiveDifference_span_X_sq_polyRatSqEndo :
    ¬ (Ideal.span {(X ^ 2 : Polynomial ℚ)}).IsReflexiveDifference RingHom.polyRatSqEndo := by
  intro hI
  refine X_notMem_span_X_sq ((@hI X).mpr ?_)
  rw [RingHom.polyRatSqEndo_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X]
  exact Ideal.subset_span rfl

/-- The difference ideal $(X^2)$ in $\mathbb{Q}[X]$ is not radical because $X^2 \in (X^2)$ while
$X \notin (X^2)$. -/
theorem not_isRadical_span_X_sq :
    ¬ (Ideal.span {(X ^ 2 : Polynomial ℚ)}).IsRadical :=
  fun hrad ↦ X_notMem_span_X_sq (hrad ⟨2, Ideal.subset_span rfl⟩)

/-- The coordinate-swap automorphism $(a, b) \mapsto (b, a)$ on $\mathbb{Q} \times \mathbb{Q}$ is
inversive. -/
theorem isInversive_prodComm_rat :
    ((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) : ℚ × ℚ →+* ℚ × ℚ).IsInversive :=
  (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).isInversive

/-- Under the coordinate-swap automorphism on $\mathbb{Q} \times \mathbb{Q}$, the zero ideal $\bot$
is a reflexive difference ideal. -/
theorem isReflexiveDifference_bot_prodComm_rat :
    (⊥ : Ideal (ℚ × ℚ)).IsReflexiveDifference
      (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom := by
  intro x
  simp only [Ideal.mem_bot, RingEquiv.toRingHom_eq_coe]
  exact ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦ RingEquiv.prodComm.injective (by simpa using hx)⟩

/-- Under the coordinate-swap automorphism $\sigma(a, b) = (b, a)$ on
$\mathbb{Q} \times \mathbb{Q}$, the zero ideal $\bot$ is not a perfect difference ideal because
$(1, 0) \cdot \sigma(1, 0) = (0, 0)$ while $(1, 0) \ne (0, 0)$. -/
theorem not_isPerfectDifference_bot_prodComm_rat :
    ¬ (⊥ : Ideal (ℚ × ℚ)).IsPerfectDifference
      (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom := by
  intro hperf
  have hprod : (∏ i : Fin 2, (((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom)^[i.val])
      ((1, 0) : ℚ × ℚ)) ∈ (⊥ : Ideal (ℚ × ℚ)) := by
    rw [Fin.prod_univ_two]
    simp
  have hmem := hperf.2 1 Fin.val hprod
  simp at hmem

/-- Combined separation witness on $\mathbb{Q} \times \mathbb{Q}$: under the inversive
coordinate-swap automorphism, the zero ideal $\bot$ is both a reflexive difference ideal and a
radical ideal, yet is not a perfect difference ideal. -/
theorem bot_prodComm_rat_reflexive_radical_inversive_not_perfect :
    ((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) : ℚ × ℚ →+* ℚ × ℚ).IsInversive ∧
      (⊥ : Ideal (ℚ × ℚ)).IsReflexiveDifference
        (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom ∧
      (⊥ : Ideal (ℚ × ℚ)).IsRadical ∧
      ¬ (⊥ : Ideal (ℚ × ℚ)).IsPerfectDifference
        (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom :=
  ⟨isInversive_prodComm_rat, isReflexiveDifference_bot_prodComm_rat, Ideal.isRadical_bot,
    not_isPerfectDifference_bot_prodComm_rat⟩

end SeparationWitnesses

end Ideal
