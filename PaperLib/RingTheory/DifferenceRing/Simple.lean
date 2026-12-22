module

public import PaperLib.RingTheory.DifferenceRing.Ideal

/-!
# Simple Difference Rings, Maximal Difference Ideals, and Polynomial Shifts

This module develops the foundational theory of simple difference rings, maximal difference ideals,
fields of constants, polynomial shift simplicity, Artin--Schreier characteristic-$p$ obstructions,
and finite cyclic-shift product rings over canonical ring endomorphisms `σ : R →+* R` and
automorphisms `σ : R ≃+* R`:

- **Simple difference rings, maximal difference ideals, and cyclic shifts**
  (`RingHom.IsSimpleDifferenceRing`, `Ideal.IsMaximalDifference`, `Pi.cyclicShiftEquiv`):
  simplicity over general associative unital semirings, maximal proper difference ideals,
  equivalence invariance (`RingEquiv.isSimpleDifferenceRing_iff`,
  `RingEquiv.isMaximalDifference_comap_iff`), Zorn existence above any proper difference ideal
  (`Ideal.exists_le_isMaximalDifference`), and the quotient simplicity criterion
  (`Ideal.Quotient.isSimpleDifferenceRing_differenceEndo_iff`).
- **Automatic injectivity, reducedness, and field of constants**
  (`RingHom.IsSimpleDifferenceRing.injective`, `RingHom.IsSimpleDifferenceRing.isReduced`,
  `RingHom.IsSimpleDifferenceRing.isField_eqLocus`):
  every commutative simple difference ring has injective endomorphism, reflexive difference ideals,
  trivial nilradical, and a field of $\sigma$-fixed constants `σ.eqLocus (RingHom.id R)`.
- **Polynomial unit shift simplicity, Artin--Schreier obstruction, and cyclic products**
  (`Polynomial.shiftEquiv`, `Polynomial.isSimpleDifferenceRing_shiftEquiv`,
  `Polynomial.not_isSimpleDifferenceRing_shiftEquiv_of_charP`,
  `Pi.isSimpleDifferenceRing_cyclicShiftEquiv`):
  over a characteristic-zero field $K$, $(K[X], X \mapsto X + 1)$ is an inversive simple difference
  integral domain even though $K[X]$ is not a field; in prime characteristic $p$, $(X^p - X)$ is a
  proper nonzero difference ideal obstructing simplicity; and for $n \ge 1$,
  $(K^{\mathbb{Z}/n\mathbb{Z}}, \tau_{\mathrm{cyc}})$ is Noetherian, inversive, and simple (yet not
  an integral domain for $n = 2$).

For the ascending-chain reflexivity theorem and minimal-prime Chinese Remainder decomposition of
Noetherian inversive simple difference rings, see
`PaperLib.RingTheory.DifferenceRing.NoetherianSimple`.

## Main declarations

- `RingHom.IsSimpleDifferenceRing`, `Ideal.IsMaximalDifference`, `Pi.cyclicShiftEquiv`:
  simple difference rings, maximal difference ideals, and cyclic-shift automorphisms on
  `ZMod n → R`.
- `Ideal.exists_le_isMaximalDifference`, `Ideal.exists_isMaximalDifference`,
  `Ideal.Quotient.isSimpleDifferenceRing_differenceEndo_iff`: Zorn existence of maximal difference
  ideals and quotient simplicity criterion.
- `RingHom.IsSimpleDifferenceRing.injective`,
  `RingHom.IsSimpleDifferenceRing.isReflexiveDifference`,
  `RingHom.IsSimpleDifferenceRing.isReduced`, `RingHom.IsSimpleDifferenceRing.isUnit_of_eq`,
  `RingHom.IsSimpleDifferenceRing.isField_eqLocus`: structural invariants and constant field of a
  commutative simple difference ring.
- `Polynomial.shiftEquiv`, `Polynomial.isSimpleDifferenceRing_shiftEquiv`,
  `Polynomial.not_isSimpleDifferenceRing_shiftEquiv_of_charP`,
  `Pi.isSimpleDifferenceRing_cyclicShiftEquiv`, `Pi.not_isDomain_zmod_two`: polynomial shift
  simplicity in characteristic zero, Artin--Schreier obstruction in characteristic $p$, and
  finite cyclic-shift product simplicity.
-/

@[expose] public section

/-! ### Simple difference rings, maximal difference ideals, and cyclic shifts -/

namespace RingHom

section Semiring

variable {R : Type*} [Semiring R]

/-- A difference semiring $(R, \sigma)$ is a simple difference ring if $R$ is nontrivial
($0 \ne 1$) and every $\sigma$-difference ideal of $R$ equals $\bot$ or $\top$. -/
def IsSimpleDifferenceRing (σ : R →+* R) : Prop :=
  Nontrivial R ∧ ∀ I : Ideal R, I.IsDifference σ → I = ⊥ ∨ I = ⊤

/-- Definitional equality for `RingHom.IsSimpleDifferenceRing`. -/
theorem isSimpleDifferenceRing_def (σ : R →+* R) :
    σ.IsSimpleDifferenceRing =
      (Nontrivial R ∧ ∀ I : Ideal R, I.IsDifference σ → I = ⊥ ∨ I = ⊤) :=
  rfl

@[simp, grind =]
theorem isSimpleDifferenceRing_iff {σ : R →+* R} :
    σ.IsSimpleDifferenceRing ↔
      Nontrivial R ∧ ∀ I : Ideal R, I.IsDifference σ → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- Every simple difference semiring is nontrivial ($0 \ne 1$). -/
theorem IsSimpleDifferenceRing.nontrivial {σ : R →+* R} (h : σ.IsSimpleDifferenceRing) :
    Nontrivial R :=
  h.1

/-- Every difference ideal in a simple difference semiring equals $\bot$ or $\top$. -/
theorem IsSimpleDifferenceRing.eq_bot_or_eq_top {σ : R →+* R} (h : σ.IsSimpleDifferenceRing)
    {I : Ideal R} (hI : I.IsDifference σ) : I = ⊥ ∨ I = ⊤ :=
  h.2 I hI

/-- Every proper difference ideal in a simple difference semiring is the zero ideal $\bot$. -/
theorem IsSimpleDifferenceRing.eq_bot_of_ne_top {σ : R →+* R} (h : σ.IsSimpleDifferenceRing)
    {I : Ideal R} (hI : I.IsDifference σ) (hne : I ≠ ⊤) : I = ⊥ :=
  (h.eq_bot_or_eq_top hI).resolve_right hne

/-- Every nonzero difference ideal in a simple difference semiring is the unit ideal $\top$. -/
theorem IsSimpleDifferenceRing.eq_top_of_ne_bot {σ : R →+* R} (h : σ.IsSimpleDifferenceRing)
    {I : Ideal R} (hI : I.IsDifference σ) (hne : I ≠ ⊥) : I = ⊤ :=
  (h.eq_bot_or_eq_top hI).resolve_left hne

end Semiring

end RingHom

namespace RingEquiv

/-- Simplicity of a difference semiring is preserved across any ring isomorphism intertwining the
endomorphisms. -/
theorem isSimpleDifferenceRing_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {σ : R →+* R} {τ : S →+* S} (he : (e : R →+* S).comp σ = τ.comp (e : R →+* S)) :
    σ.IsSimpleDifferenceRing ↔ τ.IsSimpleDifferenceRing := by
  have he_symm : (e.symm : S →+* R).comp τ = σ.comp (e.symm : S →+* R) := by
    ext y
    apply e.injective
    have h1 := RingHom.congr_fun he (e.symm y)
    simpa only [RingHom.comp_apply, RingHom.coe_coe, e.apply_symm_apply] using h1.symm
  refine ⟨fun h ↦ ⟨e.toEquiv.nontrivial_congr.mp h.nontrivial, fun J hJ ↦ ?_⟩,
    fun h ↦ ⟨e.toEquiv.nontrivial_congr.mpr h.nontrivial, fun I hI ↦ ?_⟩⟩
  · rcases h.eq_bot_or_eq_top (hJ.comap he) with hbot | htop
    · left
      rw [← Ideal.map_comap_of_surjective (e : R →+* S) e.surjective J, hbot, Ideal.map_bot]
    · right
      rw [← Ideal.map_comap_of_surjective (e : R →+* S) e.surjective J, htop,
        Ideal.map_top]
  · rcases h.eq_bot_or_eq_top (hI.comap he_symm) with hbot | htop
    · left
      rw [← Ideal.map_comap_of_surjective (e.symm : S →+* R) e.symm.surjective I, hbot,
        Ideal.map_bot]
    · right
      rw [← Ideal.map_comap_of_surjective (e.symm : S →+* R) e.symm.surjective I, htop,
        Ideal.map_top]

end RingEquiv

namespace Ideal

section Semiring

variable {R : Type*} [Semiring R]

/-- A left ideal $I$ of a semiring $R$ is a maximal difference ideal with respect to
$\sigma : R \to R$ if $I \ne \top$, $I$ is a $\sigma$-difference ideal, and every
$\sigma$-difference ideal strictly containing $I$ equals $\top$. -/
def IsMaximalDifference (I : Ideal R) (σ : R →+* R) : Prop :=
  I ≠ ⊤ ∧ I.IsDifference σ ∧ ∀ ⦃J : Ideal R⦄, J.IsDifference σ → I < J → J = ⊤

/-- Definitional equality for `Ideal.IsMaximalDifference`. -/
theorem isMaximalDifference_def (I : Ideal R) (σ : R →+* R) :
    I.IsMaximalDifference σ =
      (I ≠ ⊤ ∧ I.IsDifference σ ∧ ∀ ⦃J : Ideal R⦄, J.IsDifference σ → I < J → J = ⊤) :=
  rfl

@[simp, grind =]
theorem isMaximalDifference_iff {I : Ideal R} {σ : R →+* R} :
    I.IsMaximalDifference σ ↔
      I ≠ ⊤ ∧ I.IsDifference σ ∧ ∀ ⦃J : Ideal R⦄, J.IsDifference σ → I < J → J = ⊤ :=
  Iff.rfl

/-- Every maximal difference ideal is proper ($I \ne \top$). -/
theorem IsMaximalDifference.ne_top {I : Ideal R} {σ : R →+* R}
    (h : I.IsMaximalDifference σ) : I ≠ ⊤ :=
  h.1

/-- Every maximal difference ideal is a difference ideal. -/
theorem IsMaximalDifference.isDifference {I : Ideal R} {σ : R →+* R}
    (h : I.IsMaximalDifference σ) : I.IsDifference σ :=
  h.2.1

/-- Any difference ideal strictly containing a maximal difference ideal equals $\top$. -/
theorem IsMaximalDifference.eq_top_of_lt {I J : Ideal R} {σ : R →+* R}
    (h : I.IsMaximalDifference σ) (hJ : J.IsDifference σ) (hlt : I < J) : J = ⊤ :=
  h.2.2 hJ hlt

/-- Any difference ideal containing a maximal difference ideal $I$ equals either $I$ or $\top$. -/
theorem IsMaximalDifference.eq_or_eq_top_of_le {I J : Ideal R} {σ : R →+* R}
    (h : I.IsMaximalDifference σ) (hJ : J.IsDifference σ) (hle : I ≤ J) : J = I ∨ J = ⊤ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (h.eq_top_of_lt hJ hlt)

/-- The zero ideal $\bot$ is a maximal $\sigma$-difference ideal if and only if $(R, \sigma)$ is a
simple difference semiring. -/
theorem isMaximalDifference_bot_iff {σ : R →+* R} :
    (⊥ : Ideal R).IsMaximalDifference σ ↔ σ.IsSimpleDifferenceRing := by
  rw [isMaximalDifference_iff, RingHom.isSimpleDifferenceRing_iff]
  refine ⟨fun ⟨hne, _, hmax⟩ ↦ ⟨?_, fun J hJ ↦ ?_⟩, fun ⟨hnt, hsim⟩ ↦
    ⟨bot_ne_top, isDifference_bot σ, fun J hJ hlt ↦ (hsim J hJ).resolve_left hlt.ne'⟩⟩
  · exact nontrivial_of_ne 0 1 fun h01 ↦
      hne ((Ideal.eq_top_iff_one (⊥ : Ideal R)).mpr (h01 ▸ Submodule.zero_mem ⊥))
  · rcases eq_bot_or_bot_lt J with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (hmax hJ hlt)

end Semiring

end Ideal

namespace RingEquiv

/-- Maximality of a difference ideal is preserved under contraction along any ring isomorphism
intertwining the endomorphisms. -/
theorem isMaximalDifference_comap_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {σ : R →+* R} {τ : S →+* S} (he : (e : R →+* S).comp σ = τ.comp (e : R →+* S))
    {J : Ideal S} :
    (J.comap (e : R →+* S)).IsMaximalDifference σ ↔ J.IsMaximalDifference τ := by
  have he_symm : (e.symm : S →+* R).comp τ = σ.comp (e.symm : S →+* R) := by
    ext y
    apply e.injective
    have h1 := RingHom.congr_fun he (e.symm y)
    simpa only [RingHom.comp_apply, RingHom.coe_coe, e.apply_symm_apply] using h1.symm
  have hmap_comap : ∀ K : Ideal S, (K.comap (e : R →+* S)).map (e : R →+* S) = K := fun K ↦
    Ideal.map_comap_of_surjective (e : R →+* S) e.surjective K
  have hcomap_symm : ∀ I : Ideal R, (I.comap (e.symm : S →+* R)).comap (e : R →+* S) = I :=
    fun I ↦ by
      ext x
      simp only [Ideal.mem_comap, RingHom.coe_coe, e.symm_apply_apply]
  rw [Ideal.isMaximalDifference_iff, Ideal.isMaximalDifference_iff]
  refine ⟨fun ⟨hne, hdiff, hmax⟩ ↦ ⟨fun htop ↦ hne (htop ▸ Ideal.comap_top), ?_, fun K hK hJK ↦ ?_⟩,
    fun ⟨hne, hdiff, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, hdiff.comap he, fun I hI hlt ↦ ?_⟩⟩
  · have h1 := hdiff.comap he_symm
    have h2 : (J.comap (e : R →+* S)).comap (e.symm : S →+* R) = J := by
      ext y
      simp only [Ideal.mem_comap, RingHom.coe_coe, e.apply_symm_apply]
    rwa [h2] at h1
  · have hlt : J.comap (e : R →+* S) < K.comap (e : R →+* S) :=
      lt_of_le_of_ne (Ideal.comap_mono hJK.le) fun heq ↦
        hJK.ne (by rw [← hmap_comap J, ← hmap_comap K, heq])
    rw [← hmap_comap K, hmax (hK.comap he) hlt, Ideal.map_top]
  · rw [← hmap_comap J, htop, Ideal.map_top]
  · set K : Ideal S := I.comap (e.symm : S →+* R)
    have hJK : J < K := by
      refine lt_of_le_of_ne (fun y hy ↦ ?_) (fun heq ↦ hlt.ne ?_)
      · have hmem : e.symm y ∈ J.comap (e : R →+* S) := by
          simpa only [Ideal.mem_comap, RingHom.coe_coe, e.apply_symm_apply] using hy
        exact hlt.le hmem
      · rw [← hcomap_symm I]
        exact congrArg (Ideal.comap (e : R →+* S)) heq
    rw [← hcomap_symm I, hmax (hI.comap he_symm) hJK, Ideal.comap_top]

end RingEquiv

namespace Pi

section Semiring

/-- The cyclic-shift ring automorphism $\tau_{\mathrm{cyc}}$ on $R^{\mathbb{Z}/n\mathbb{Z}}$
sending $f$ to $i \mapsto f(i + 1)$, with inverse sending $f$ to $i \mapsto f(i - 1)$. -/
def cyclicShiftEquiv (R : Type*) [Semiring R] (n : ℕ) :
    (ZMod n → R) ≃+* (ZMod n → R) where
  toFun f i := f (i + 1)
  invFun f i := f (i - 1)
  left_inv f := funext fun i ↦ congrArg f (sub_add_cancel i 1)
  right_inv f := funext fun i ↦ congrArg f (add_sub_cancel_right i 1)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional equality for `Pi.cyclicShiftEquiv`. -/
theorem cyclicShiftEquiv_def (R : Type*) [Semiring R] (n : ℕ) (f : ZMod n → R) :
    cyclicShiftEquiv R n f = fun i ↦ f (i + 1) :=
  rfl

/-- Definitional equality for `(Pi.cyclicShiftEquiv R n).symm`. -/
theorem cyclicShiftEquiv_symm_def (R : Type*) [Semiring R] (n : ℕ) (f : ZMod n → R) :
    (cyclicShiftEquiv R n).symm f = fun i ↦ f (i - 1) :=
  rfl

@[simp, grind =]
theorem cyclicShiftEquiv_apply (R : Type*) [Semiring R] (n : ℕ) (f : ZMod n → R) (i : ZMod n) :
    cyclicShiftEquiv R n f i = f (i + 1) :=
  rfl

@[simp, grind =]
theorem cyclicShiftEquiv_symm_apply (R : Type*) [Semiring R] (n : ℕ) (f : ZMod n → R)
    (i : ZMod n) : (cyclicShiftEquiv R n).symm f i = f (i - 1) :=
  rfl

/-- Iterating `Pi.cyclicShiftEquiv` $k$ times shifts the index by $k$ in
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem cyclicShiftEquiv_iterate_apply (R : Type*) [Semiring R] (n k : ℕ) (f : ZMod n → R)
    (i : ZMod n) :
    (((cyclicShiftEquiv R n : (ZMod n → R) →+* (ZMod n → R))^[k]) f) i = f (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change cyclicShiftEquiv R n
        (((cyclicShiftEquiv R n : (ZMod n → R) →+* (ZMod n → R))^[k]) f) i = f (i + ↑(k + 1))
    rw [cyclicShiftEquiv_apply, ih, Nat.cast_add, Nat.cast_one, add_assoc,
      add_comm 1 (k : ZMod n), ← add_assoc]

/-- The cyclic-shift automorphism `Pi.cyclicShiftEquiv` is inversive over any semiring. -/
theorem isInversive_cyclicShiftEquiv (R : Type*) [Semiring R] (n : ℕ) :
    (cyclicShiftEquiv R n : (ZMod n → R) →+* (ZMod n → R)).IsInversive :=
  (cyclicShiftEquiv R n).isInversive

end Semiring

end Pi

/-! ### Existence of maximal difference ideals and quotient simplicity -/

namespace Ideal

section ZornSemiring

variable {R : Type*} [Semiring R]

/-- Over any associative unital semiring $R$ with endomorphism $\sigma : R \to R$, every proper
$\sigma$-difference ideal $I \ne \top$ is contained in a maximal $\sigma$-difference ideal $M$. -/
theorem exists_le_isMaximalDifference {σ : R →+* R} {I : Ideal R} (hne : I ≠ ⊤)
    (hI : I.IsDifference σ) : ∃ M : Ideal R, I ≤ M ∧ M.IsMaximalDifference σ := by
  let S : Set (Ideal R) := {J : Ideal R | I ≤ J ∧ J ≠ ⊤ ∧ J.IsDifference σ}
  have hIS : I ∈ S := ⟨le_rfl, hne, hI⟩
  obtain ⟨M, hIM, hmax⟩ := zorn_le_nonempty₀ S (fun c hc hchain J₀ hJ₀ ↦ by
    refine ⟨sSup c, ⟨(hc hJ₀).1.trans (le_sSup hJ₀), ?_,
      IsDifference.sSup fun J hJ ↦ (hc hJ).2.2⟩, fun J hJ ↦ le_sSup hJ⟩
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hchain.directedOn]
    rintro ⟨J, hJc, h1⟩
    exact (hc hJc).2.1 ((Ideal.eq_top_iff_one J).mpr h1)) I hIS
  refine ⟨M, hIM, hmax.prop.2.1, hmax.prop.2.2, fun J hJ hlt ↦ ?_⟩
  by_contra hJtop
  have hJS : J ∈ S := ⟨hIM.trans hlt.le, hJtop, hJ⟩
  exact hlt.not_ge (hmax.le_of_ge hJS hlt.le)

/-- Every nontrivial difference semiring possesses at least one maximal difference ideal. -/
theorem exists_isMaximalDifference [Nontrivial R] (σ : R →+* R) :
    ∃ M : Ideal R, M.IsMaximalDifference σ := by
  obtain ⟨M, _, hM⟩ := exists_le_isMaximalDifference (I := (⊥ : Ideal R)) bot_ne_top
    (isDifference_bot σ)
  exact ⟨M, hM⟩

end ZornSemiring

namespace Quotient

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$ with $\sigma$-difference ideal $I$, the quotient difference ring
$(R / I, \bar{\sigma}_I)$ is simple if and only if $I$ is a maximal $\sigma$-difference ideal. -/
theorem isSimpleDifferenceRing_differenceEndo_iff {σ : R →+* R} {I : Ideal R}
    (hI : I.IsDifference σ) :
    (Ideal.Quotient.differenceEndo σ hI).IsSimpleDifferenceRing ↔ I.IsMaximalDifference σ := by
  rw [RingHom.isSimpleDifferenceRing_iff, Ideal.isMaximalDifference_iff]
  refine ⟨fun ⟨hnt, hsim⟩ ↦ ⟨Ideal.Quotient.nontrivial_iff.mp hnt, hI, fun J hJ hlt ↦ ?_⟩,
    fun ⟨hne, _, hmax⟩ ↦ ⟨Ideal.Quotient.nontrivial_iff.mpr hne, fun Q hQ ↦ ?_⟩⟩
  · have hcomap : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
      rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hlt.le]
    have hJmap : (J.map (Ideal.Quotient.mk I)).IsDifference (Ideal.Quotient.differenceEndo σ hI) :=
      (Ideal.Quotient.isDifference_comap_mk_iff hI _).mp (hcomap.symm ▸ hJ)
    rcases hsim _ hJmap with hbot | htop
    · exfalso
      apply hlt.ne'
      rw [← hcomap, hbot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    · rw [← hcomap, htop, Ideal.comap_top]
  · set J : Ideal R := Q.comap (Ideal.Quotient.mk I)
    have hJ : J.IsDifference σ := (Ideal.Quotient.isDifference_comap_mk_iff hI Q).mpr hQ
    have hIJ : I ≤ J := by
      rw [← Ideal.mk_ker (I := I), RingHom.ker_eq_comap_bot]
      exact Ideal.comap_mono bot_le
    have hmap : J.map (Ideal.Quotient.mk I) = Q :=
      Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Q
    rcases eq_or_lt_of_le hIJ with hIJ_eq | hlt
    · left
      rw [← hmap, ← hIJ_eq, Ideal.map_quotient_self]
    · right
      rw [← hmap, hmax hJ hlt, Ideal.map_top]

end CommRing

end Quotient

end Ideal

/-! ### Injectivity, reducedness, and field of constants -/

namespace RingHom

namespace IsSimpleDifferenceRing

section CommRing

variable {R : Type*} [CommRing R] {σ : R →+* R}

/-- In a commutative simple difference ring $(R, \sigma)$, the endomorphism $\sigma$ is
automatically injective. -/
theorem injective (h : σ.IsSimpleDifferenceRing) : Function.Injective σ := by
  have := h.nontrivial
  rw [RingHom.injective_iff_ker_eq_bot]
  refine h.eq_bot_of_ne_top (Ideal.isDifference_ker_self σ) ?_
  rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
  exact one_ne_zero

/-- In a commutative simple difference ring $(R, \sigma)$, every $\sigma$-difference ideal is
automatically reflexive. -/
theorem isReflexiveDifference (h : σ.IsSimpleDifferenceRing) {I : Ideal R}
    (hI : I.IsDifference σ) : I.IsReflexiveDifference σ := by
  rcases h.eq_bot_or_eq_top hI with rfl | rfl
  · rw [Ideal.isReflexiveDifference_iff]
    intro a
    simp only [Ideal.mem_bot, map_eq_zero_iff σ h.injective]
  · exact Ideal.isReflexiveDifference_top σ

/-- Every commutative simple difference ring is reduced ($\sqrt{(0)} = (0)$). -/
theorem isReduced (h : σ.IsSimpleDifferenceRing) : IsReduced R := by
  have := h.nontrivial
  have hrad_ne_top : (⊥ : Ideal R).radical ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_radical_iff]
    rintro ⟨n, hn⟩
    rw [Ideal.mem_bot, one_pow] at hn
    exact one_ne_zero hn
  have hrad_bot : (⊥ : Ideal R).radical = ⊥ :=
    h.eq_bot_of_ne_top (Ideal.isDifference_bot σ).radical hrad_ne_top
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  have hx : x ∈ (⊥ : Ideal R).radical := Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_bot.mpr hn⟩
  rwa [hrad_bot, Ideal.mem_bot] at hx

/-- In a commutative simple difference ring $(R, \sigma)$, every nonzero $\sigma$-fixed element
$c \in R$ ($\sigma(c) = c$, $c \ne 0$) is a unit in $R$. -/
theorem isUnit_of_eq (h : σ.IsSimpleDifferenceRing) {c : R} (hc : σ c = c) (hc0 : c ≠ 0) :
    IsUnit c := by
  rw [← Ideal.span_singleton_eq_top]
  refine h.eq_top_of_ne_bot (Ideal.isDifference_span_singleton_of_eq hc) ?_
  intro hbot
  have hc_mem : c ∈ (⊥ : Ideal R) := hbot ▸ Ideal.subset_span rfl
  exact hc0 (Ideal.mem_bot.mp hc_mem)

/-- In a commutative simple difference ring $(R, \sigma)$, every nonzero $\sigma$-fixed element
$c \in R$ admits a multiplicative inverse $u \in R$ that is also fixed by $\sigma$. -/
theorem exists_mul_eq_one_of_eq (h : σ.IsSimpleDifferenceRing) {c : R} (hc : σ c = c)
    (hc0 : c ≠ 0) : ∃ u : R, c * u = 1 ∧ σ u = u := by
  obtain ⟨u, hcu⟩ := (h.isUnit_of_eq hc hc0).exists_right_inv
  refine ⟨u, hcu, ?_⟩
  have hσ : c * σ u = 1 := by
    calc
      c * σ u = σ c * σ u := by rw [hc]
      _ = σ (c * u) := (map_mul σ c u).symm
      _ = 1 := by rw [hcu, map_one]
  calc
    σ u = 1 * σ u := (one_mul (σ u)).symm
    _ = (u * c) * σ u := by rw [mul_comm u c, hcu]
    _ = u * (c * σ u) := mul_assoc u c (σ u)
    _ = u := by rw [hσ, mul_one]

/-- The fixed subring of constants $R^\sigma = \{c \in R \mid \sigma(c) = c\}$ of a commutative
simple difference ring $(R, \sigma)$ is a field. -/
theorem isField_eqLocus (h : σ.IsSimpleDifferenceRing) :
    IsField (σ.eqLocus (RingHom.id R)) where
  exists_pair_ne := by
    have := h.nontrivial
    exact ⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    have ha0 : (a : R) ≠ 0 := fun h0 ↦ ha (Subtype.ext h0)
    have ha_eq : σ (a : R) = (a : R) := a.property
    obtain ⟨u, hcu, hσu⟩ := h.exists_mul_eq_one_of_eq ha_eq ha0
    exact ⟨⟨u, hσu⟩, Subtype.ext hcu⟩

end CommRing

end IsSimpleDifferenceRing

end RingHom

/-! ### Polynomial shift simplicity, Artin--Schreier obstruction, and cyclic products -/

namespace Polynomial

section ShiftEquiv

/-- The unit shift ring automorphism $P(X) \mapsto P(X + 1)$ on $R[X]$ over a commutative ring $R$,
with inverse $P(X) \mapsto P(X - 1)$. -/
noncomputable def shiftEquiv (R : Type*) [CommRing R] : Polynomial R ≃+* Polynomial R where
  toFun := aeval (X + 1 : Polynomial R)
  invFun := aeval (X - 1 : Polynomial R)
  left_inv P := by
    have hcomp :
        (aeval (X - 1 : Polynomial R)).comp (aeval (X + 1 : Polynomial R)) =
          AlgHom.id R (Polynomial R) := by
      ext
      simp
    exact AlgHom.congr_fun hcomp P
  right_inv P := by
    have hcomp :
        (aeval (X + 1 : Polynomial R)).comp (aeval (X - 1 : Polynomial R)) =
          AlgHom.id R (Polynomial R) := by
      ext
      simp
    exact AlgHom.congr_fun hcomp P
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional equality for `Polynomial.shiftEquiv`. -/
theorem shiftEquiv_def (R : Type*) [CommRing R] (P : Polynomial R) :
    shiftEquiv R P = aeval (X + 1 : Polynomial R) P :=
  rfl

/-- Definitional equality for `(Polynomial.shiftEquiv R).symm`. -/
theorem shiftEquiv_symm_def (R : Type*) [CommRing R] (P : Polynomial R) :
    (shiftEquiv R).symm P = aeval (X - 1 : Polynomial R) P :=
  rfl

@[simp, grind =]
theorem shiftEquiv_C (R : Type*) [CommRing R] (r : R) :
    shiftEquiv R (C r) = C r :=
  aeval_C (X + 1 : Polynomial R) r

@[simp, grind =]
theorem shiftEquiv_X (R : Type*) [CommRing R] :
    shiftEquiv R (X : Polynomial R) = X + 1 :=
  aeval_X (X + 1 : Polynomial R)

@[simp, grind =]
theorem shiftEquiv_symm_C (R : Type*) [CommRing R] (r : R) :
    (shiftEquiv R).symm (C r) = C r :=
  aeval_C (X - 1 : Polynomial R) r

@[simp, grind =]
theorem shiftEquiv_symm_X (R : Type*) [CommRing R] :
    (shiftEquiv R).symm (X : Polynomial R) = X - 1 :=
  aeval_X (X - 1 : Polynomial R)

@[simp, grind =]
theorem shiftEquiv_eval (R : Type*) [CommRing R] (P : Polynomial R) (x : R) :
    (shiftEquiv R P).eval x = P.eval (x + 1) := by
  have hcomp :
      (evalRingHom x).comp (aeval (X + 1 : Polynomial R)).toRingHom = evalRingHom (x + 1) := by
    ext <;> simp
  exact RingHom.congr_fun hcomp P

@[simp, grind =]
theorem shiftEquiv_symm_eval (R : Type*) [CommRing R] (P : Polynomial R) (x : R) :
    ((shiftEquiv R).symm P).eval x = P.eval (x - 1) := by
  have hcomp :
      (evalRingHom x).comp (aeval (X - 1 : Polynomial R)).toRingHom = evalRingHom (x - 1) := by
    ext <;> simp
  exact RingHom.congr_fun hcomp P

/-- `Polynomial.shiftEquiv` agrees pointwise with the Taylor shift `Polynomial.taylor 1`. -/
theorem shiftEquiv_eq_taylor (R : Type*) [CommRing R] (P : Polynomial R) :
    shiftEquiv R P = taylor 1 P := by
  have hcomp : aeval (X + 1 : Polynomial R) = taylorAlgHom (1 : R) := by
    ext
    simp [taylor_X]
  exact AlgHom.congr_fun hcomp P

/-- The polynomial unit-shift automorphism `Polynomial.shiftEquiv` is inversive. -/
theorem isInversive_shiftEquiv (R : Type*) [CommRing R] :
    (shiftEquiv R : Polynomial R →+* Polynomial R).IsInversive :=
  (shiftEquiv R).isInversive

end ShiftEquiv

section CharZeroShift

private lemma coeff_shiftEquiv_sub_eq_zero_of_natDegree_le {R : Type*} [CommRing R]
    {q : Polynomial R} {m : ℕ} (hq : q.natDegree ≤ m) :
    (shiftEquiv R q - q).coeff m = 0 := by
  rw [shiftEquiv_eq_taylor, coeff_sub, sub_eq_zero]
  rcases lt_or_eq_of_le hq with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),
      coeff_eq_zero_of_natDegree_lt hlt]
  · rw [coeff_taylor_natDegree, coeff_natDegree]

private lemma natDegree_shiftEquiv_sub_le_and_coeff {R : Type*} [CommRing R] {f : Polynomial R}
    {m : ℕ} (hdeg : f.natDegree = m + 1) :
    (shiftEquiv R f - f).natDegree ≤ m ∧
      (shiftEquiv R f - f).coeff m = f.leadingCoeff * (m + 1 : R) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hmk ↦ ?_, ?_⟩
  · have hfk : f.natDegree ≤ k := by omega
    exact coeff_shiftEquiv_sub_eq_zero_of_natDegree_le hfk
  · have herase_deg : f.eraseLead.natDegree ≤ m := by
      have hle := f.eraseLead_natDegree_le
      omega
    have hsplit : f = f.eraseLead + C f.leadingCoeff * X ^ (m + 1) := by
      simpa only [hdeg] using (f.eraseLead_add_C_mul_X_pow).symm
    conv_lhs => rw [hsplit]
    have hsub :
        shiftEquiv R (f.eraseLead + C f.leadingCoeff * X ^ (m + 1)) -
            (f.eraseLead + C f.leadingCoeff * X ^ (m + 1)) =
          (shiftEquiv R f.eraseLead - f.eraseLead) +
            C f.leadingCoeff * ((X + 1) ^ (m + 1) - X ^ (m + 1)) := by
      simp only [map_add, map_mul, map_pow, shiftEquiv_C, shiftEquiv_X]
      ring
    have hXpow : (X ^ (m + 1) : Polynomial R).coeff m = 0 := by
      rw [coeff_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt (lt_add_one m))
    rw [hsub, coeff_add, coeff_shiftEquiv_sub_eq_zero_of_natDegree_le herase_deg, zero_add,
      coeff_C_mul, coeff_sub, coeff_X_add_one_pow, hXpow, sub_zero, Nat.choose_succ_self_right,
      Nat.cast_add, Nat.cast_one]

/-- Over a field $K$ of characteristic zero, $(K[X], X \mapsto X + 1)$ is a simple difference
ring. -/
theorem isSimpleDifferenceRing_shiftEquiv (K : Type*) [Field K] [CharZero K] :
    (shiftEquiv K : Polynomial K →+* Polynomial K).IsSimpleDifferenceRing := by
  classical
  rw [RingHom.isSimpleDifferenceRing_iff]
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨f₀, hf₀I, hf₀0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have hex : ∃ d : ℕ, ∃ f : Polynomial K, f ∈ I ∧ f ≠ 0 ∧ f.natDegree = d :=
      ⟨f₀.natDegree, f₀, hf₀I, hf₀0, rfl⟩
    obtain ⟨f, hfI, hf0, hfd⟩ := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hd0 | hdpos
    · rw [hd0] at hfd
      have hc0 : f.coeff 0 ≠ 0 :=
        fun hc ↦ hf0 ((eq_C_of_natDegree_eq_zero hfd).trans (by simp [hc]))
      have huf : IsUnit f := by
        rw [eq_C_of_natDegree_eq_zero hfd]
        exact isUnit_C.mpr (IsUnit.mk0 _ hc0)
      exact Ideal.eq_top_of_isUnit_mem I hfI huf
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m : ℕ, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hfd_m : f.natDegree = m + 1 := hfd.trans hm
      set g : Polynomial K := shiftEquiv K f - f
      have hgI : g ∈ I := I.sub_mem (hI.apply_mem hfI) hfI
      obtain ⟨hg_deg, hg_coeff⟩ := natDegree_shiftEquiv_sub_le_and_coeff hfd_m
      have hg0 : g ≠ 0 := by
        intro hg_eq
        have hc : g.coeff m = 0 := by simp [hg_eq]
        rw [hg_coeff] at hc
        have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
        have hm1 : ((m : K) + 1) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero m
        exact mul_ne_zero hlc hm1 hc
      have hg_lt : g.natDegree < Nat.find hex := Nat.lt_of_le_of_lt hg_deg (hm ▸ lt_add_one m)
      exact Nat.find_min hex hg_lt ⟨g, hgI, hg0, rfl⟩

/-- Over a characteristic-zero field $K$, $(K[X], X \mapsto X + 1)$ is an inversive simple
difference integral domain even though $K[X]$ is not a field. -/
theorem isSimpleDifferenceRing_shiftEquiv_and_not_isField (K : Type*) [Field K] [CharZero K] :
    (shiftEquiv K : Polynomial K →+* Polynomial K).IsSimpleDifferenceRing ∧
      (shiftEquiv K : Polynomial K →+* Polynomial K).IsInversive ∧
      ¬ IsField (Polynomial K) :=
  ⟨isSimpleDifferenceRing_shiftEquiv K, isInversive_shiftEquiv K, Polynomial.not_isField K⟩

end CharZeroShift

section CharPArtinSchreier

/-- In prime characteristic $p$, the Artin--Schreier polynomial $X^p - X \in R[X]$ is fixed by the
unit shift $X \mapsto X + 1$. -/
theorem shiftEquiv_artinSchreier (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    shiftEquiv R (X ^ p - X) = X ^ p - X := by
  simp only [map_sub, map_pow, shiftEquiv_X, add_pow_char, one_pow]
  ring

/-- In prime characteristic $p$, the Artin--Schreier principal ideal $(X^p - X) \subseteq R[X]$ is
a difference ideal for `Polynomial.shiftEquiv R`. -/
theorem isDifference_span_artinSchreier (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] :
    (Ideal.span {(X ^ p - X : Polynomial R)}).IsDifference
      (shiftEquiv R : Polynomial R →+* Polynomial R) :=
  Ideal.isDifference_span_singleton_of_eq (shiftEquiv_artinSchreier R p)

private lemma natDegree_artinSchreier (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    (X ^ p - X : Polynomial K).natDegree = p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : (X : Polynomial K).natDegree < (X ^ p : Polynomial K).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- Over a field $K$ of prime characteristic $p$, the Artin--Schreier ideal $(X^p - X)$ is
nonzero. -/
theorem span_artinSchreier_ne_bot (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    Ideal.span {(X ^ p - X : Polynomial K)} ≠ ⊥ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [Ne, Ideal.span_singleton_eq_bot]
  intro h0
  have hdeg := natDegree_artinSchreier K p
  rw [h0, natDegree_zero] at hdeg
  omega

/-- Over a field $K$ of prime characteristic $p$, the Artin--Schreier ideal $(X^p - X)$ is proper
($(X^p - X) \ne \top$). -/
theorem span_artinSchreier_ne_top (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    Ideal.span {(X ^ p - X : Polynomial K)} ≠ ⊤ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have h0 : (X ^ p - X : Polynomial K) ≠ 0 := by
    intro h
    have hdeg := natDegree_artinSchreier K p
    rw [h, natDegree_zero] at hdeg
    omega
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hdeg := congrArg natDegree hq
  rw [natDegree_mul h0 hq0, natDegree_artinSchreier K p, natDegree_one] at hdeg
  omega

/-- Over a field $K$ of prime characteristic $p$, $(K[X], X \mapsto X + 1)$ is not a simple
difference ring because $(X^p - X)$ is a proper nonzero difference ideal. -/
theorem not_isSimpleDifferenceRing_shiftEquiv_of_charP (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    ¬ (shiftEquiv K : Polynomial K →+* Polynomial K).IsSimpleDifferenceRing := by
  intro hS
  rcases hS.eq_bot_or_eq_top (isDifference_span_artinSchreier K p) with hbot | htop
  · exact span_artinSchreier_ne_bot K p hbot
  · exact span_artinSchreier_ne_top K p htop

end CharPArtinSchreier

end Polynomial

namespace Pi

section CyclicSimple

/-- Over any field $K$ and positive integer $n \ge 1$ (`[NeZero n]`), the cyclic-shift product
$(K^{\mathbb{Z}/n\mathbb{Z}}, \tau_{\mathrm{cyc}})$ is a simple difference ring. -/
theorem isSimpleDifferenceRing_cyclicShiftEquiv (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    (cyclicShiftEquiv K n : (ZMod n → K) →+* (ZMod n → K)).IsSimpleDifferenceRing := by
  classical
  rw [RingHom.isSimpleDifferenceRing_iff]
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    rw [Ideal.eq_top_iff_one]
    obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hbot
    obtain ⟨j₀, hfj₀⟩ : ∃ j₀ : ZMod n, f j₀ ≠ 0 := Function.ne_iff.mp hf0
    have he_j₀ : Pi.single j₀ (1 : K) ∈ I := by
      have hmul : Pi.single j₀ (f j₀)⁻¹ * f = Pi.single j₀ (1 : K) := by
        ext i
        by_cases hi : i = j₀
        · subst hi
          simp [inv_mul_cancel₀ hfj₀]
        · simp [Pi.single_eq_of_ne hi]
      rw [← hmul]
      exact I.mul_mem_left _ hfI
    have he_all : ∀ i : ZMod n, Pi.single i (1 : K) ∈ I := by
      intro i
      set k : ℕ := (j₀ - i).val
      have hit := hI.iterate_mem he_j₀ k
      have heq :
          (((cyclicShiftEquiv K n : (ZMod n → K) →+* (ZMod n → K))^[k])
            (Pi.single j₀ (1 : K))) = Pi.single i (1 : K) := by
        ext x
        rw [cyclicShiftEquiv_iterate_apply]
        have hk : (k : ZMod n) = j₀ - i := ZMod.natCast_zmod_val (j₀ - i)
        rw [hk]
        by_cases hx : x = i
        · subst hx
          simp
        · have hx' : x + (j₀ - i) ≠ j₀ := by
            intro hsum
            apply hx
            calc
              x = (x + (j₀ - i)) - (j₀ - i) := (add_sub_cancel_right x (j₀ - i)).symm
              _ = j₀ - (j₀ - i) := by rw [hsum]
              _ = i := sub_sub_cancel j₀ i
          simp [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx']
      rwa [heq] at hit
    have hsum : (∑ i : ZMod n, Pi.single i (1 : K)) = (1 : ZMod n → K) := by
      ext x
      simp
    rw [← hsum]
    exact Submodule.sum_mem I fun i _ ↦ he_all i

/-- Over any field $K$ and positive integer $n \ge 1$ (`[NeZero n]`), the cyclic-shift product
$K^{\mathbb{Z}/n\mathbb{Z}}$ is simultaneously Noetherian, inversive, and simple as a difference
ring. -/
theorem isNoetherianRing_and_isSimpleDifferenceRing_cyclicShiftEquiv (K : Type*) [Field K]
    (n : ℕ) [NeZero n] :
    IsNoetherianRing (ZMod n → K) ∧
      (cyclicShiftEquiv K n : (ZMod n → K) →+* (ZMod n → K)).IsInversive ∧
      (cyclicShiftEquiv K n : (ZMod n → K) →+* (ZMod n → K)).IsSimpleDifferenceRing :=
  ⟨inferInstance, isInversive_cyclicShiftEquiv K n, isSimpleDifferenceRing_cyclicShiftEquiv K n⟩

/-- Over any field $K$, the two-factor product $K^{\mathbb{Z}/2\mathbb{Z}}$ has nontrivial
orthogonal idempotents and is therefore not an integral domain. -/
theorem not_isDomain_zmod_two (K : Type*) [Field K] : ¬ IsDomain (ZMod 2 → K) := by
  intro hdom
  let e₀ : ZMod 2 → K := Pi.single 0 1
  let e₁ : ZMod 2 → K := Pi.single 1 1
  have hmul : e₀ * e₁ = 0 := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp [e₀, e₁]
    · simp [e₀, Pi.single_eq_of_ne hi]
  rcases mul_eq_zero.mp hmul with he0 | he1
  · have h1 : e₀ 0 = 0 := congrFun he0 0
    simp [e₀] at h1
  · have h1 : e₁ 1 = 0 := congrFun he1 1
    simp [e₁] at h1

end CyclicSimple

end Pi

/-! ### Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- Concrete characteristic-zero simplicity witness: $(\mathbb{Q}[X], X \mapsto X + 1)$ is a
simple difference ring. -/
theorem Polynomial.isSimpleDifferenceRing_shiftEquiv_rat :
    (Polynomial.shiftEquiv ℚ : Polynomial ℚ →+* Polynomial ℚ).IsSimpleDifferenceRing :=
  Polynomial.isSimpleDifferenceRing_shiftEquiv ℚ

/-- Concrete characteristic-$2$ non-simplicity witness:
$((\mathbb{Z}/2\mathbb{Z})[X], X \mapsto X + 1)$ is not a simple difference ring because
$(X^2 - X)$ is a proper nonzero difference ideal. -/
theorem Polynomial.not_isSimpleDifferenceRing_shiftEquiv_zmod_two :
    ¬ (Polynomial.shiftEquiv (ZMod 2) :
        Polynomial (ZMod 2) →+* Polynomial (ZMod 2)).IsSimpleDifferenceRing := by
  intro hS
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiff := Polynomial.isDifference_span_artinSchreier (ZMod 2) 2
  rcases hS.eq_bot_or_eq_top hdiff with hbot | htop
  · have hmem : (Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2)) ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span rfl
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 1) (Ideal.mem_bot.mp hmem)
    simp at hc
  · have h1 : (1 : Polynomial (ZMod 2)) ∈
        Ideal.span {(Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2))} :=
      htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have hev := congrArg (Polynomial.eval 0) hq
    simp at hev

/-- Concrete Noetherian inversive non-domain simplicity witness:
$(\mathbb{Q}^{\mathbb{Z}/2\mathbb{Z}}, \tau_{\mathrm{cyc}})$ is Noetherian, inversive, simple as a
difference ring, and not an integral domain. -/
theorem Pi.isSimpleDifferenceRing_cyclicShiftEquiv_rat_two :
    IsNoetherianRing (ZMod 2 → ℚ) ∧
      (Pi.cyclicShiftEquiv ℚ 2 : (ZMod 2 → ℚ) →+* (ZMod 2 → ℚ)).IsInversive ∧
      (Pi.cyclicShiftEquiv ℚ 2 : (ZMod 2 → ℚ) →+* (ZMod 2 → ℚ)).IsSimpleDifferenceRing ∧
      ¬ IsDomain (ZMod 2 → ℚ) :=
  ⟨inferInstance, Pi.isInversive_cyclicShiftEquiv ℚ 2,
    Pi.isSimpleDifferenceRing_cyclicShiftEquiv ℚ 2, Pi.not_isDomain_zmod_two ℚ⟩

/-- Concrete positive maximality witness: the zero ideal $\bot$ of $\mathbb{Q}[X]$ is a maximal
difference ideal under `Polynomial.shiftEquiv ℚ`. -/
theorem Ideal.isMaximalDifference_bot_shiftEquiv_rat :
    (⊥ : Ideal (Polynomial ℚ)).IsMaximalDifference
      (Polynomial.shiftEquiv ℚ : Polynomial ℚ →+* Polynomial ℚ) :=
  Ideal.isMaximalDifference_bot_iff.mpr Polynomial.isSimpleDifferenceRing_shiftEquiv_rat

/-- Concrete non-maximality witness: the zero ideal $\bot$ of $\mathbb{Z}$ is not a maximal
difference ideal under `RingHom.id ℤ` because $(2)$ is a proper nonzero difference ideal. -/
theorem Ideal.not_isMaximalDifference_bot_id_int :
    ¬ (⊥ : Ideal ℤ).IsMaximalDifference (RingHom.id ℤ) := by
  intro hmax
  have h2_diff : (Ideal.span {(2 : ℤ)}).IsDifference (RingHom.id ℤ) :=
    Ideal.isDifference_span_singleton_of_eq rfl
  have hlt : (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)} := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ Ideal.subset_span rfl
    exact absurd (Ideal.mem_bot.mp hmem) (by decide)
  have htop := hmax.eq_top_of_lt h2_diff hlt
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  omega

end ConcreteWitnesses
