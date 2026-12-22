module

public import PaperLib.LinearAlgebra.Submodule.Saturation
public import PaperLib.RingTheory.Submodule.ColonLocalization
public import PaperLib.RingTheory.Submodule.Primary
public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.Module.Pi

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# 2-Absorbing Ideals and Submodules

Over a commutative semiring $R$, a proper ideal $I \neq \top$ is *2-absorbing*
(`Ideal.IsTwoAbsorbing`) if $a b c \in I$ implies $a b \in I$, $a c \in I$, or $b c \in I$. For an
$R$-module $M$, a proper submodule $F \neq \top$ is *2-absorbing* (`Submodule.IsTwoAbsorbing`) if
$(a b) \cdot m \in F$ implies $a b \in (F :_R M)$, $a \cdot m \in F$, or $b \cdot m \in F$.

## Main declarations

- `Ideal.IsTwoAbsorbing`, `Ideal.IsPrime.isTwoAbsorbing`, `Ideal.IsPrime.inf_isTwoAbsorbing`,
  `Ideal.IsTwoAbsorbing.forall_mul_mem_of_forall_mul_mul_mem`, `Ideal.IsTwoAbsorbing.comap`,
  `Ideal.isTwoAbsorbing_comap_iff_of_surjective`, `Ideal.IsTwoAbsorbing.map_of_surjective`.
- `TrivSqZeroExt.isTwoAbsorbing_comap_fstHom_iff`, `TrivSqZeroExt.isTwoAbsorbing_prodIdeal_top_iff`,
  `TrivSqZeroExt.isTwoAbsorbing_of_prodIdeal`,
  `TrivSqZeroExt.isTwoAbsorbing_submodule_of_prodIdeal`.
- `Submodule.IsTwoAbsorbing`, `Submodule.isTwoAbsorbing_iff_idealIsTwoAbsorbing`,
  `Submodule.IsPrime.isTwoAbsorbing`, `Submodule.IsPrime.inf_isTwoAbsorbing`,
  `Submodule.IsPPrimary`, `Submodule.IsPPrimary.isTwoAbsorbing_of_pow_le`,
  `Submodule.IsPPrimary.isTwoAbsorbing_of_pow_smul_top_le`,
  `Submodule.IsTwoAbsorbing.isTwoAbsorbing_colon`,
  `Submodule.IsTwoAbsorbing.isTwoAbsorbing_colon_univ`, `Submodule.IsTwoAbsorbing.le_comap_lsmul`,
  `Submodule.IsTwoAbsorbing.comap_lsmul`, `Submodule.IsTwoAbsorbing.iInf_of_chain`,
  `Submodule.IsTwoAbsorbing.iSup_of_chain_of_finite`.
- `Submodule.colon_univ_comap_semilinear_of_surjective`, `Submodule.IsTwoAbsorbing.comap`,
  `Submodule.isTwoAbsorbing_comap_iff_of_surjective`, `Submodule.IsTwoAbsorbing.map_of_surjective`,
  `Submodule.isTwoAbsorbing_comap_mkQ_iff`, `Submodule.isTwoAbsorbing_map_mkQ_iff`,
  `Submodule.isTwoAbsorbing_bot_quotient_iff`, `Submodule.isTwoAbsorbing_of_isPrincipal_top`,
  `Submodule.IsTwoAbsorbing.isTwoAbsorbing_localized'_of_ne_top`,
  `Submodule.IsTwoAbsorbing.isTwoAbsorbing_localized'_of_finite`, `Submodule.zeroDivisorsOn`,
  `Submodule.disjoint_zeroDivisorsOn_iff_isSaturatedBy`,
  `Submodule.isTwoAbsorbing_of_isTwoAbsorbing_localized'`.
- `Submodule.piSubmodule`, `Submodule.isTwoAbsorbing_piSubmodule_iff`, `Submodule.prodPair`,
  `Submodule.isTwoAbsorbing_prodPair_iff`, `Submodule.isTwoAbsorbing_span_singleton_four_int`,
  `Submodule.isTwoAbsorbing_span_singleton_six_int`,
  `Submodule.not_isTwoAbsorbing_span_singleton_twelve_int`,
  `Submodule.not_isTwoAbsorbing_bot_quotient_span_thirty_int`,
  `Submodule.not_isTwoAbsorbing_bot_prod_int_quotient_six`,
  `Submodule.not_isTwoAbsorbing_prodPair_bot_int_quotient_six`.

## References

* Abuzer Gündüz, *On 2-absorbing submodules and their Amalgamations*, arXiv:2510.09863 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 2-absorbing ideals -/

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R] {I : Ideal R}

/-- An ideal $I$ of a commutative semiring $R$ is *2-absorbing* if $I \neq \top$ and $a b c \in I$
implies $a b \in I$, $a c \in I$, or $b c \in I$. -/
def IsTwoAbsorbing (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄, a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I

/-- Definitional unfolding of `Ideal.IsTwoAbsorbing`. -/
theorem isTwoAbsorbing_def :
    I.IsTwoAbsorbing =
      (I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄, a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I) := rfl

/-- Characterization of `Ideal.IsTwoAbsorbing` by properness and triple-product absorption. -/
theorem isTwoAbsorbing_iff :
    I.IsTwoAbsorbing ↔
      I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄, a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I := Iff.rfl

/-- Every 2-absorbing ideal is proper. -/
theorem IsTwoAbsorbing.ne_top (hI : I.IsTwoAbsorbing) : I ≠ ⊤ := hI.1

/-- If $a b c \in I$ for a 2-absorbing ideal $I$, then $a b \in I$, $a c \in I$, or $b c \in I$. -/
theorem IsTwoAbsorbing.mul_mem_or (hI : I.IsTwoAbsorbing) {a b c : R} (h : a * b * c ∈ I) :
    a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I := hI.2 h

/-- The improper ideal $\top$ is never 2-absorbing. -/
@[simp]
theorem not_isTwoAbsorbing_top : ¬ (⊤ : Ideal R).IsTwoAbsorbing := fun h ↦ h.ne_top rfl

/-- A subsingleton semiring admits no 2-absorbing ideals. -/
theorem not_exists_isTwoAbsorbing_of_subsingleton [Subsingleton R] :
    ¬ ∃ I : Ideal R, I.IsTwoAbsorbing := fun ⟨I, hI⟩ ↦
  hI.ne_top ((eq_top_iff_one I).mpr (Subsingleton.elim (1 : R) 0 ▸ I.zero_mem))

/-- Every prime ideal of a commutative semiring is 2-absorbing. -/
theorem IsPrime.isTwoAbsorbing (hI : I.IsPrime) : I.IsTwoAbsorbing :=
  ⟨hI.ne_top,
    fun {a _ _} habc ↦ (hI.mem_or_mem habc).imp id fun hc ↦ Or.inl (I.mul_mem_left a hc)⟩

/-- The intersection of any two prime ideals of a commutative semiring is 2-absorbing. -/
theorem IsPrime.inf_isTwoAbsorbing {P₁ P₂ : Ideal R} (h₁ : P₁.IsPrime) (h₂ : P₂.IsPrime) :
    (P₁ ⊓ P₂).IsTwoAbsorbing := by
  refine ⟨fun h ↦ h₁.ne_top (top_unique (h.symm.le.trans inf_le_left)), fun {a b c} habc ↦ ?_⟩
  have hP₁ : a ∈ P₁ ∨ b ∈ P₁ ∨ c ∈ P₁ :=
    (h₁.mem_or_mem habc.1).elim (fun hab ↦ (h₁.mem_or_mem hab).imp id Or.inl) (Or.inr ∘ Or.inr)
  have hP₂ : a ∈ P₂ ∨ b ∈ P₂ ∨ c ∈ P₂ :=
    (h₂.mem_or_mem habc.2).elim (fun hab ↦ (h₂.mem_or_mem hab).imp id Or.inl) (Or.inr ∘ Or.inr)
  rcases hP₁ with ha₁ | hb₁ | hc₁ <;> rcases hP₂ with ha₂ | hb₂ | hc₂
  · exact Or.inl ⟨P₁.mul_mem_right b ha₁, P₂.mul_mem_right b ha₂⟩
  · exact Or.inl ⟨P₁.mul_mem_right b ha₁, P₂.mul_mem_left a hb₂⟩
  · exact Or.inr (Or.inl ⟨P₁.mul_mem_right c ha₁, P₂.mul_mem_left a hc₂⟩)
  · exact Or.inl ⟨P₁.mul_mem_left a hb₁, P₂.mul_mem_right b ha₂⟩
  · exact Or.inl ⟨P₁.mul_mem_left a hb₁, P₂.mul_mem_left a hb₂⟩
  · exact Or.inr (Or.inr ⟨P₁.mul_mem_right c hb₁, P₂.mul_mem_left b hc₂⟩)
  · exact Or.inr (Or.inl ⟨P₁.mul_mem_left a hc₁, P₂.mul_mem_right c ha₂⟩)
  · exact Or.inr (Or.inr ⟨P₁.mul_mem_left b hc₁, P₂.mul_mem_right c hb₂⟩)
  · exact Or.inr (Or.inr ⟨P₁.mul_mem_left b hc₁, P₂.mul_mem_left b hc₂⟩)

/-- Pulling back a 2-absorbing ideal along a semiring homomorphism yields a 2-absorbing ideal. -/
theorem IsTwoAbsorbing.comap {S : Type*} [CommSemiring S] {J : Ideal S} (hJ : J.IsTwoAbsorbing)
    (f : R →+* S) : (J.comap f).IsTwoAbsorbing := by
  refine ⟨comap_ne_top f hJ.ne_top, fun {a b c} habc ↦ ?_⟩
  simp only [mem_comap, map_mul] at habc ⊢
  exact hJ.mul_mem_or habc

/-- Surjective semiring homomorphisms preserve and reflect 2-absorbing preimage ideals. -/
theorem isTwoAbsorbing_comap_iff_of_surjective {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Surjective f) {J : Ideal S} :
    (J.comap f).IsTwoAbsorbing ↔ J.IsTwoAbsorbing := by
  refine ⟨fun h ↦ ⟨fun htop ↦ h.ne_top (htop ▸ comap_top), fun {x y z} hxyz ↦ ?_⟩,
    fun hJ ↦ hJ.comap f⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨c, rfl⟩ := hf z
  have habc : a * b * c ∈ J.comap f := by simpa only [mem_comap, map_mul] using hxyz
  simpa only [mem_comap, map_mul] using h.mul_mem_or habc

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, if $I$ is 2-absorbing and $a b k \in I$ for every $k \in K$, then
$a b \in I$, $a k \in I$ for every $k \in K$, or $b k \in I$ for every $k \in K$. -/
theorem IsTwoAbsorbing.forall_mul_mem_of_forall_mul_mul_mem {I : Ideal R} (hI : I.IsTwoAbsorbing)
    (K : Ideal R) {a b : R} (h : ∀ k ∈ K, a * b * k ∈ I) :
    a * b ∈ I ∨ (∀ k ∈ K, a * k ∈ I) ∨ (∀ k ∈ K, b * k ∈ I) := by
  by_contra! hnot
  rcases hnot with ⟨hab, ⟨k₁, hk₁K, hak₁⟩, ⟨k₂, hk₂K, hbk₂⟩⟩
  have hbk₁ : b * k₁ ∈ I := ((hI.mul_mem_or (h k₁ hk₁K)).resolve_left hab).resolve_left hak₁
  have hak₂ : a * k₂ ∈ I := ((hI.mul_mem_or (h k₂ hk₂K)).resolve_left hab).resolve_right hbk₂
  rcases (hI.mul_mem_or (h (k₁ + k₂) (K.add_mem hk₁K hk₂K))).resolve_left hab with ha_s | hb_s
  · rw [mul_add] at ha_s
    exact hak₁ ((add_sub_cancel_right (a * k₁) (a * k₂)).symm ▸ I.sub_mem ha_s hak₂)
  · rw [mul_add] at hb_s
    exact hbk₂ ((add_sub_cancel_left (b * k₁) (b * k₂)).symm ▸ I.sub_mem hb_s hbk₁)

/-- Surjective ring homomorphisms map 2-absorbing ideals above $\ker f$ to 2-absorbing ideals. -/
theorem IsTwoAbsorbing.map_of_surjective {S : Type*} [CommRing S] {f : R →+* S} {I : Ideal R}
    (hI : I.IsTwoAbsorbing) (hf : Function.Surjective f) (hker : RingHom.ker f ≤ I) :
    (I.map f).IsTwoAbsorbing := by
  rw [← isTwoAbsorbing_comap_iff_of_surjective hf, comap_map_of_surjective f hf,
    ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  exact hI

end CommRing

end Ideal

/-! ### 2-absorbing and `P`-primary submodules -/

namespace Submodule

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {F : Submodule R M}

/-- A submodule $F \le M$ over a commutative semiring $R$ is *2-absorbing* if $F \neq \top$ and
$(a b) \cdot m \in F$ implies $a b \in (F :_R M)$, $a \cdot m \in F$, or $b \cdot m \in F$. -/
protected def IsTwoAbsorbing (F : Submodule R M) : Prop :=
  F ≠ ⊤ ∧ ∀ ⦃a b : R⦄ ⦃m : M⦄,
    (a * b) • m ∈ F → a * b ∈ F.colon Set.univ ∨ a • m ∈ F ∨ b • m ∈ F

/-- Definitional unfolding of `Submodule.IsTwoAbsorbing`. -/
theorem isTwoAbsorbing_def :
    F.IsTwoAbsorbing =
      (F ≠ ⊤ ∧ ∀ ⦃a b : R⦄ ⦃m : M⦄,
        (a * b) • m ∈ F → a * b ∈ F.colon Set.univ ∨ a • m ∈ F ∨ b • m ∈ F) := rfl

/-- Characterization of `Submodule.IsTwoAbsorbing`. -/
theorem isTwoAbsorbing_iff :
    F.IsTwoAbsorbing ↔
      F ≠ ⊤ ∧ ∀ ⦃a b : R⦄ ⦃m : M⦄,
        (a * b) • m ∈ F → a * b ∈ F.colon Set.univ ∨ a • m ∈ F ∨ b • m ∈ F := Iff.rfl

/-- Every 2-absorbing submodule is proper. -/
theorem IsTwoAbsorbing.ne_top (hF : F.IsTwoAbsorbing) : F ≠ ⊤ := hF.1

/-- Absorption disjunction for `(a * b) • m ∈ F` when `F.IsTwoAbsorbing`. -/
theorem IsTwoAbsorbing.mem_or_mem (hF : F.IsTwoAbsorbing) {a b : R} {m : M}
    (h : (a * b) • m ∈ F) : a * b ∈ F.colon Set.univ ∨ a • m ∈ F ∨ b • m ∈ F := hF.2 h

/-- The improper submodule $\top$ is never 2-absorbing. -/
@[simp]
theorem not_isTwoAbsorbing_top : ¬ (⊤ : Submodule R M).IsTwoAbsorbing := fun h ↦ h.ne_top rfl

/-- A subsingleton module admits no 2-absorbing submodules. -/
theorem not_exists_isTwoAbsorbing_of_subsingleton [Subsingleton M] :
    ¬ ∃ F : Submodule R M, F.IsTwoAbsorbing := fun ⟨F, hF⟩ ↦
  hF.ne_top (eq_top_iff'.mpr fun x ↦ Subsingleton.elim x 0 ▸ F.zero_mem)

/-- On an ideal $I$ viewed as an $R$-submodule of $R$, `Submodule.IsTwoAbsorbing` agrees with
`Ideal.IsTwoAbsorbing`. -/
theorem isTwoAbsorbing_iff_idealIsTwoAbsorbing {I : Ideal R} :
    Submodule.IsTwoAbsorbing (I : Submodule R R) ↔ I.IsTwoAbsorbing := by
  rw [isTwoAbsorbing_iff, Ideal.isTwoAbsorbing_iff, colon_univ]
  simp only [smul_eq_mul]

/-- Every prime submodule is 2-absorbing. -/
theorem IsPrime.isTwoAbsorbing {P : Submodule R M} (hP : P.IsPrime) : P.IsTwoAbsorbing :=
  ⟨hP.ne_top, fun {a b m} habm ↦ (hP.mem_or_mem (mul_smul a b m ▸ habm)).elim (Or.inr ∘ Or.inr)
    fun ha ↦ Or.inl ((P.colon Set.univ).mul_mem_right b ha)⟩

/-- The intersection of any two prime submodules of $M$ is 2-absorbing. -/
theorem IsPrime.inf_isTwoAbsorbing {P₁ P₂ : Submodule R M} (h₁ : P₁.IsPrime) (h₂ : P₂.IsPrime) :
    (P₁ ⊓ P₂).IsTwoAbsorbing := by
  refine ⟨fun h ↦ h₁.ne_top (top_unique (h.symm.le.trans inf_le_left)), fun {a b m} habm ↦ ?_⟩
  by_cases hm₁ : m ∈ P₁
  · rcases h₂.mem_or_mem (mul_smul a b m ▸ habm.2) with hbm₂ | ha₂
    · exact Or.inr (Or.inr ⟨P₁.smul_mem b hm₁, hbm₂⟩)
    · exact Or.inr (Or.inl ⟨P₁.smul_mem a hm₁, mem_colon_univ_iff.mp ha₂ m⟩)
  · by_cases hm₂ : m ∈ P₂
    · rcases h₁.mem_or_mem (mul_smul a b m ▸ habm.1) with hbm₁ | ha₁
      · exact Or.inr (Or.inr ⟨hbm₁, P₂.smul_mem b hm₂⟩)
      · exact Or.inr (Or.inl ⟨mem_colon_univ_iff.mp ha₁ m, P₂.smul_mem a hm₂⟩)
    · rw [inf_colon]
      exact Or.inl ⟨h₁.mem_colon_univ_of_smul_mem habm.1 hm₁,
        h₂.mem_colon_univ_of_smul_mem habm.2 hm₂⟩

/-- A submodule $F \le M$ is *$P$-primary* if $F$ is primary and $\sqrt{(F :_R M)} = P$. -/
protected def IsPPrimary (F : Submodule R M) (P : Ideal R) : Prop :=
  F.IsPrimary ∧ (F.colon Set.univ).radical = P

/-- Definitional unfolding of `Submodule.IsPPrimary`. -/
theorem isPPrimary_def {P : Ideal R} :
    F.IsPPrimary P = (F.IsPrimary ∧ (F.colon Set.univ).radical = P) := rfl

/-- Characterization of `Submodule.IsPPrimary`. -/
theorem isPPrimary_iff {P : Ideal R} :
    F.IsPPrimary P ↔ F.IsPrimary ∧ (F.colon Set.univ).radical = P := Iff.rfl

/-- Every $P$-primary submodule is primary. -/
theorem IsPPrimary.isPrimary {P : Ideal R} (h : F.IsPPrimary P) : F.IsPrimary := h.1

/-- The radical of $(F :_R M)$ for a $P$-primary submodule $F$ equals $P$. -/
theorem IsPPrimary.radical_eq {P : Ideal R} (h : F.IsPPrimary P) : (F.colon Set.univ).radical = P :=
  h.2

/-- If $F$ is $P$-primary, then $P$ is a prime ideal of $R$. -/
theorem IsPPrimary.isPrime {P : Ideal R} (h : F.IsPPrimary P) : P.IsPrime :=
  h.2 ▸ h.1.isPrime_radical_colon

/-- Every $P$-primary submodule is proper. -/
theorem IsPPrimary.ne_top {P : Ideal R} (h : F.IsPPrimary P) : F ≠ ⊤ := h.1.ne_top

/-- Any $P$-primary submodule $F$ satisfying $P^2 \le (F :_R M)$ is 2-absorbing. -/
theorem IsPPrimary.isTwoAbsorbing_of_pow_le {P : Ideal R} (h : F.IsPPrimary P)
    (hpow : P ^ 2 ≤ F.colon Set.univ) : F.IsTwoAbsorbing := by
  refine ⟨h.ne_top, fun {a b m} habm ↦ ?_⟩
  by_cases ha : a ∈ P
  · by_cases hb : b ∈ P
    · exact Or.inl (hpow (sq P ▸ Ideal.mul_mem_mul ha hb))
    · have hbam : b • (a • m) ∈ F := by rwa [← mul_smul, mul_comm]
      exact Or.inr (Or.inl (h.isPrimary.mem_of_smul_mem hbam (h.radical_eq ▸ hb)))
  · exact Or.inr (Or.inr (h.isPrimary.mem_of_smul_mem (mul_smul a b m ▸ habm) (h.radical_eq ▸ ha)))

/-- Any $P$-primary submodule $F$ satisfying $P^2 \cdot \top \le F$ is 2-absorbing. -/
theorem IsPPrimary.isTwoAbsorbing_of_pow_smul_top_le {P : Ideal R} (h : F.IsPPrimary P)
    (hsmul : P ^ 2 • (⊤ : Submodule R M) ≤ F) : F.IsTwoAbsorbing :=
  h.isTwoAbsorbing_of_pow_le fun _ hr ↦
    mem_colon_univ_iff.mpr fun _ ↦ hsmul (smul_mem_smul hr mem_top)

/-- Every submodule $F$ is contained in `F.comap (LinearMap.lsmul R M r)`. -/
theorem IsTwoAbsorbing.le_comap_lsmul (F : Submodule R M) (r : R) :
    F ≤ F.comap (LinearMap.lsmul R M r) := fun _ hm ↦ F.smul_mem r hm

/-- For a 2-absorbing submodule $F$ and $r \notin (F :_R M)$, `F.comap (LinearMap.lsmul R M r)` is
2-absorbing. -/
theorem IsTwoAbsorbing.comap_lsmul (hF : F.IsTwoAbsorbing) {r : R} (hr : r ∉ F.colon Set.univ) :
    (F.comap (LinearMap.lsmul R M r)).IsTwoAbsorbing := by
  refine ⟨fun htop ↦ hr (mem_colon_univ_iff.mpr fun m ↦ ?_), fun {a b m} habm ↦ ?_⟩
  · exact (htop.symm ▸ mem_top : m ∈ F.comap (LinearMap.lsmul R M r))
  · rw [mem_comap, LinearMap.lsmul_apply, smul_comm r (a * b) m] at habm
    rcases hF.mem_or_mem habm with hab | ham | hbm
    · exact Or.inl (colon_mono (IsTwoAbsorbing.le_comap_lsmul F r) Set.Subset.rfl hab)
    · rw [smul_comm a r m] at ham; exact Or.inr (Or.inl ham)
    · rw [smul_comm b r m] at hbm; exact Or.inr (Or.inr hbm)

/-- In a cyclic $R$-module, any submodule whose colon ideal $(F :_R M)$ is 2-absorbing is
2-absorbing. -/
theorem isTwoAbsorbing_of_isPrincipal_top (hprin : (⊤ : Submodule R M).IsPrincipal)
    (hcol : (F.colon Set.univ).IsTwoAbsorbing) : F.IsTwoAbsorbing := by
  obtain ⟨m₀, hm₀⟩ := hprin.principal
  refine ⟨colon_univ_ne_top_iff.mp hcol.ne_top, fun {a b m} habm ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp (hm₀ ▸ mem_top : m ∈ span R {m₀})
  have habc : a * b * c ∈ F.colon Set.univ := mem_colon_univ_iff.mpr fun x ↦ by
    obtain ⟨d, rfl⟩ := mem_span_singleton.mp (hm₀ ▸ mem_top : x ∈ span R {m₀})
    rw [smul_comm (a * b * c) d m₀, mul_smul (a * b) c m₀]
    exact F.smul_mem d habm
  rcases hcol.mul_mem_or habc with hab | hac | hbc
  · exact Or.inl hab
  · exact Or.inr (Or.inl (mul_smul a c m₀ ▸ mem_colon_univ_iff.mp hac m₀))
  · exact Or.inr (Or.inr (mul_smul b c m₀ ▸ mem_colon_univ_iff.mp hbc m₀))

/-- Scalars $r \in R$ acting as zero-divisors modulo $F \le M$ ($\exists m \notin F,\, r \cdot m
\in F$). -/
def zeroDivisorsOn (F : Submodule R M) : Set R := {r | ∃ m, m ∉ F ∧ r • m ∈ F}

/-- Definitional unfolding of `Submodule.zeroDivisorsOn`. -/
theorem zeroDivisorsOn_def (F : Submodule R M) :
    F.zeroDivisorsOn = {r | ∃ m, m ∉ F ∧ r • m ∈ F} := rfl

/-- Membership characterization for `Submodule.zeroDivisorsOn`. -/
@[simp, grind =]
theorem mem_zeroDivisorsOn_iff {r : R} :
    r ∈ F.zeroDivisorsOn ↔ ∃ m, m ∉ F ∧ r • m ∈ F := Iff.rfl

/-- `F.zeroDivisorsOn` is disjoint from $U$ if and only if $F$ is $U$-saturated. -/
theorem disjoint_zeroDivisorsOn_iff_isSaturatedBy {U : Submonoid R} :
    Disjoint F.zeroDivisorsOn (U : Set R) ↔ F.IsSaturatedBy U := by
  rw [Set.disjoint_left, isSaturatedBy_def]
  exact ⟨fun h s hs m hsm ↦ by_contra fun hm ↦ h ⟨m, hm, hsm⟩ hs,
    fun h _ ⟨_, hm, hrm⟩ hrU ↦ hm (h hrU hrm)⟩

end CommSemiring

end Submodule

/-! ### 2-absorbing ideals in trivial square-zero extensions -/

namespace TrivSqZeroExt

open PaperLib.TrivSqZeroExt (prodIdeal inl_mem_prodIdeal_iff inr_mem_prodIdeal_iff)

variable {R M : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

/-- Preimage of $I$ along `TrivSqZeroExt.fstHom R R M` is 2-absorbing iff $I$ is 2-absorbing. -/
@[simp, grind =]
theorem isTwoAbsorbing_comap_fstHom_iff {I : Ideal R} :
    (I.comap (fstHom R R M : TrivSqZeroExt R M →+* R)).IsTwoAbsorbing ↔ I.IsTwoAbsorbing :=
  Ideal.isTwoAbsorbing_comap_iff_of_surjective (fun r ↦ ⟨inl r, fst_inl M r⟩)

/-- A split ideal $I \oplus \top$ in `TrivSqZeroExt R M` is 2-absorbing iff $I$ is 2-absorbing. -/
@[simp, grind =]
theorem isTwoAbsorbing_prodIdeal_top_iff {I : Ideal R}
    {hIF : ∀ r ∈ I, ∀ m : M, r • m ∈ (⊤ : Submodule R M)} :
    (prodIdeal I (⊤ : Submodule R M) hIF).IsTwoAbsorbing ↔ I.IsTwoAbsorbing := by
  have heq : prodIdeal I (⊤ : Submodule R M) hIF = I.comap (fstHom R R M) := by ext x; simp
  rw [heq, isTwoAbsorbing_comap_fstHom_iff]

/-- If `prodIdeal I F hIF` is 2-absorbing in `TrivSqZeroExt R M`, then $I$ is 2-absorbing in $R$. -/
theorem isTwoAbsorbing_of_prodIdeal {I : Ideal R} {F : Submodule R M}
    {hIF : ∀ r ∈ I, ∀ m : M, r • m ∈ F} (h : (prodIdeal I F hIF).IsTwoAbsorbing) :
    I.IsTwoAbsorbing := by
  have hcomap : (prodIdeal I F hIF).comap (inlHom R M) = I := by ext r; simp [F.zero_mem]
  exact hcomap ▸ h.comap (inlHom R M)

/-- If $F \neq \top$ and `prodIdeal I F hIF` is 2-absorbing, then $F$ is 2-absorbing in $M$. -/
theorem isTwoAbsorbing_submodule_of_prodIdeal {I : Ideal R} {F : Submodule R M}
    {hIF : ∀ r ∈ I, ∀ m : M, r • m ∈ F} (hF : F ≠ ⊤)
    (h : (prodIdeal I F hIF).IsTwoAbsorbing) : F.IsTwoAbsorbing := by
  refine ⟨hF, fun {a b m} habm ↦ ?_⟩
  have hprod : (inl a * inl b * inr m : TrivSqZeroExt R M) ∈ prodIdeal I F hIF := by
    rwa [← inl_mul, inl_mul_inr, inr_mem_prodIdeal_iff]
  rcases h.mul_mem_or hprod with hab | ham | hbm
  · rw [← inl_mul, inl_mem_prodIdeal_iff] at hab
    exact Or.inl (Submodule.mem_colon_univ_iff.mpr (hIF (a * b) hab))
  · rw [inl_mul_inr, inr_mem_prodIdeal_iff] at ham; exact Or.inr (Or.inl ham)
  · rw [inl_mul_inr, inr_mem_prodIdeal_iff] at hbm; exact Or.inr (Or.inr hbm)

end TrivSqZeroExt

namespace Submodule

/-! ### Semilinear, quotient, colon, chain, and localization transfers -/

section SemilinearCommSemiring

variable {R₁ R₂ M N : Type*} [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M] [AddCommMonoid N] [Module R₁ M] [Module R₂ N]

private lemma comap_semilinear_ne_top_iff {f : R₁ →+* R₂} {φ : M →ₛₗ[f] N}
    (hφ : Function.Surjective φ) {Q : Submodule R₂ N} : Q.comap φ ≠ ⊤ ↔ Q ≠ ⊤ := by
  refine not_congr ⟨fun htop ↦ eq_top_iff'.mpr fun y ↦ ?_,
    fun htop ↦ eq_top_iff'.mpr fun x ↦ htop ▸ mem_top⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact (htop.symm ▸ mem_top : x ∈ Q.comap φ)

/-- Along a module-surjective semilinear map $\varphi : M \to_f N$, `(Q.comap φ).colon Set.univ`
equals `(Q.colon Set.univ).comap f`. -/
theorem colon_univ_comap_semilinear_of_surjective {f : R₁ →+* R₂} {φ : M →ₛₗ[f] N}
    (hφ : Function.Surjective φ) (Q : Submodule R₂ N) :
    (Q.comap φ).colon Set.univ = (Q.colon Set.univ).comap f := by
  ext r
  simp only [mem_colon_univ_iff, mem_comap, map_smulₛₗ, Ideal.mem_comap]
  exact (hφ.forall (p := fun y ↦ f r • y ∈ Q)).symm

/-- Preimage of a 2-absorbing submodule $Q$ along $\varphi : M \to_f N$ is 2-absorbing when
proper. -/
theorem IsTwoAbsorbing.comap {f : R₁ →+* R₂} {φ : M →ₛₗ[f] N} {Q : Submodule R₂ N}
    (hQ : Q.IsTwoAbsorbing) (hne : Q.comap φ ≠ ⊤) : (Q.comap φ).IsTwoAbsorbing := by
  refine ⟨hne, fun {a b m} habm ↦ ?_⟩
  rw [mem_comap, map_smulₛₗ, map_mul] at habm
  rcases hQ.mem_or_mem habm with hab | ham | hbm
  · refine Or.inl (mem_colon_univ_iff.mpr fun x ↦ ?_)
    rw [mem_comap, map_smulₛₗ, map_mul]
    exact mem_colon_univ_iff.mp hab (φ x)
  · exact Or.inr (Or.inl (by simpa only [mem_comap, map_smulₛₗ] using ham))
  · exact Or.inr (Or.inr (by simpa only [mem_comap, map_smulₛₗ] using hbm))

/-- Preimage along $\varphi : M \to_f N$ with $f$ and $\varphi$ surjective preserves and reflects
2-absorbing submodules. -/
theorem isTwoAbsorbing_comap_iff_of_surjective {f : R₁ →+* R₂} {φ : M →ₛₗ[f] N}
    (hf : Function.Surjective f) (hφ : Function.Surjective φ) {Q : Submodule R₂ N} :
    (Q.comap φ).IsTwoAbsorbing ↔ Q.IsTwoAbsorbing := by
  refine ⟨fun h ↦ ⟨(comap_semilinear_ne_top_iff hφ).mp h.ne_top, fun {x y n} hxyn ↦ ?_⟩,
    fun hQ ↦ hQ.comap ((comap_semilinear_ne_top_iff hφ).mpr hQ.ne_top)⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨m, rfl⟩ := hφ n
  have habm : (a * b) • m ∈ Q.comap φ := by simpa only [mem_comap, map_smulₛₗ, map_mul] using hxyn
  rcases h.mem_or_mem habm with hab | ham | hbm
  · rw [colon_univ_comap_semilinear_of_surjective hφ, Ideal.mem_comap, map_mul] at hab
    exact Or.inl hab
  · exact Or.inr (Or.inl (by simpa only [mem_comap, map_smulₛₗ] using ham))
  · exact Or.inr (Or.inr (by simpa only [mem_comap, map_smulₛₗ] using hbm))

private lemma isPrime_comap_semilinear_of_surjective {f : R₁ →+* R₂} {φ : M →ₛₗ[f] N}
    (hφ : Function.Surjective φ) {P : Submodule R₂ N} (hP : P.IsPrime) :
    (P.comap φ).IsPrime := by
  refine isPrime_iff.mpr ⟨(comap_semilinear_ne_top_iff hφ).mpr hP.ne_top, fun {r x} hrx ↦ ?_⟩
  rw [colon_univ_comap_semilinear_of_surjective hφ]
  exact hP.mem_or_mem (by simpa only [mem_comap, map_smulₛₗ] using hrx)

end SemilinearCommSemiring

section SemilinearCommRing

variable {R₁ R₂ M N : Type*} [CommRing R₁] [CommRing R₂]
  [AddCommGroup M] [AddCommGroup N] [Module R₁ M] [Module R₂ N]

/-- Surjective semilinear maps carry 2-absorbing submodules above $\ker \varphi$ to 2-absorbing
submodules. -/
theorem IsTwoAbsorbing.map_of_surjective {f : R₁ →+* R₂} [RingHomSurjective f]
    {φ : M →ₛₗ[f] N} {F : Submodule R₁ M} (hF : F.IsTwoAbsorbing) (hφ : Function.Surjective φ)
    (hker : LinearMap.ker φ ≤ F) : (F.map φ).IsTwoAbsorbing := by
  rw [← isTwoAbsorbing_comap_iff_of_surjective RingHomSurjective.is_surjective hφ, comap_map_eq,
    sup_eq_left.mpr hker]
  exact hF

end SemilinearCommRing

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Preimage along `Submodule.mkQ` preserves and reflects 2-absorbing submodules. -/
@[simp, grind =]
theorem isTwoAbsorbing_comap_mkQ_iff {N : Submodule R M} {Q : Submodule R (M ⧸ N)} :
    (Q.comap N.mkQ).IsTwoAbsorbing ↔ Q.IsTwoAbsorbing :=
  isTwoAbsorbing_comap_iff_of_surjective Function.surjective_id (mkQ_surjective N)

/-- For $N \le K \le M$, $K / N \le M / N$ is 2-absorbing if and only if $K$ is 2-absorbing. -/
theorem isTwoAbsorbing_map_mkQ_iff {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).IsTwoAbsorbing ↔ K.IsTwoAbsorbing := by
  rw [← isTwoAbsorbing_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The zero submodule $\bot \le M / N$ is 2-absorbing if and only if $N$ is 2-absorbing in $M$. -/
theorem isTwoAbsorbing_bot_quotient_iff {N : Submodule R M} :
    (⊥ : Submodule R (M ⧸ N)).IsTwoAbsorbing ↔ N.IsTwoAbsorbing := by
  rw [← mkQ_map_self N, isTwoAbsorbing_map_mkQ_iff le_rfl]

/-- Over a commutative ring, if $F$ is 2-absorbing and $\neg (K \le F)$, then $(F :_R K)$ is
2-absorbing. -/
theorem IsTwoAbsorbing.isTwoAbsorbing_colon {F K : Submodule R M} (hF : F.IsTwoAbsorbing)
    (hKF : ¬ K ≤ F) : (F.colon (K : Set M)).IsTwoAbsorbing := by
  refine ⟨fun htop ↦ hKF (colon_eq_top_iff_subset.mp htop), fun {a b c} habc ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨hab, hac, hbc⟩
  have hab_u : a * b ∉ F.colon Set.univ :=
    fun h ↦ hab (colon_mono le_rfl (Set.subset_univ (K : Set M)) h)
  simp only [mem_colon, SetLike.mem_coe, not_forall] at hac hbc
  obtain ⟨k₁, hk₁K, hac₁⟩ := hac
  obtain ⟨k₂, hk₂K, hbc₂⟩ := hbc
  have h₁ : (a * b) • (c • k₁) ∈ F := mul_smul (a * b) c k₁ ▸ mem_colon.mp habc k₁ hk₁K
  have hbc₁ : (b * c) • k₁ ∈ F := by
    simpa only [mul_smul] using
      ((hF.mem_or_mem h₁).resolve_left hab_u).resolve_left (mul_smul a c k₁ ▸ hac₁)
  have h₂ : (a * b) • (c • k₂) ∈ F := mul_smul (a * b) c k₂ ▸ mem_colon.mp habc k₂ hk₂K
  have hac₂ : (a * c) • k₂ ∈ F := by
    simpa only [mul_smul] using
      ((hF.mem_or_mem h₂).resolve_left hab_u).resolve_right (mul_smul b c k₂ ▸ hbc₂)
  have h₁₂ : (a * b) • (c • (k₁ + k₂)) ∈ F :=
    mul_smul (a * b) c (k₁ + k₂) ▸ mem_colon.mp habc (k₁ + k₂) (K.add_mem hk₁K hk₂K)
  rcases (hF.mem_or_mem h₁₂).resolve_left hab_u with ha₁₂ | hb₁₂
  · rw [← mul_smul, smul_add] at ha₁₂
    exact hac₁ ((add_sub_cancel_right ((a * c) • k₁) ((a * c) • k₂)).symm ▸ F.sub_mem ha₁₂ hac₂)
  · rw [← mul_smul, smul_add] at hb₁₂
    exact hbc₂ ((add_sub_cancel_left ((b * c) • k₁) ((b * c) • k₂)).symm ▸ F.sub_mem hb₁₂ hbc₁)

/-- Over a commutative ring, the colon ideal $(F :_R M)$ of any 2-absorbing submodule $F$ is
2-absorbing. -/
theorem IsTwoAbsorbing.isTwoAbsorbing_colon_univ {F : Submodule R M} (hF : F.IsTwoAbsorbing) :
    (F.colon Set.univ).IsTwoAbsorbing := by
  have htop : ((⊤ : Submodule R M) : Set M) = Set.univ := rfl
  rw [← htop]
  exact hF.isTwoAbsorbing_colon fun h ↦ hF.ne_top (top_unique h)

/-- The infimum of a nonempty chain of 2-absorbing submodules is 2-absorbing. -/
theorem IsTwoAbsorbing.iInf_of_chain {ι : Type*} [Nonempty ι] {F : ι → Submodule R M}
    (hchain : ∀ i j, F i ≤ F j ∨ F j ≤ F i) (hF : ∀ i, (F i).IsTwoAbsorbing) :
    (⨅ i, F i).IsTwoAbsorbing := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun htop ↦ (hF i₀).ne_top (top_unique (htop.symm.le.trans (iInf_le F i₀))),
    fun {a b m} habm ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨hab, ham, hbm⟩
  rw [mem_iInf, not_forall] at ham hbm
  obtain ⟨i₁, hi₁⟩ := ham
  obtain ⟨i₂, hi₂⟩ := hbm
  refine hab (mem_colon_univ_iff.mpr fun x ↦ (mem_iInf F).mpr fun k ↦ ?_)
  obtain ⟨j, hj₁, hj₂, hjk⟩ : ∃ j, F j ≤ F i₁ ∧ F j ≤ F i₂ ∧ F j ≤ F k := by
    rcases hchain i₁ i₂ with h12 | h21
    · exact (hchain i₁ k).elim (fun h1k ↦ ⟨i₁, le_rfl, h12, h1k⟩)
        (fun hk1 ↦ ⟨k, hk1, hk1.trans h12, le_rfl⟩)
    · exact (hchain i₂ k).elim (fun h2k ↦ ⟨i₂, h21, le_rfl, h2k⟩)
        (fun hk2 ↦ ⟨k, hk2.trans h21, hk2, le_rfl⟩)
  have hab_j : a * b ∈ (F j).colon Set.univ :=
    (((hF j).mem_or_mem ((mem_iInf F).mp habm j)).resolve_right
      (not_or.mpr ⟨fun h ↦ hi₁ (hj₁ h), fun h ↦ hi₂ (hj₂ h)⟩))
  exact hjk (mem_colon_univ_iff.mp hab_j x)

private lemma exists_mem_of_mem_iSup_of_chain {ι : Type*} [Nonempty ι]
    {F : ι → Submodule R M} (hchain : ∀ i j, F i ≤ F j ∨ F j ≤ F i)
    {x : M} (hx : x ∈ ⨆ i, F i) : ∃ i, x ∈ F i := by
  refine iSup_induction F (motive := fun y ↦ ∃ i, y ∈ F i) hx (fun i _ hy ↦ ⟨i, hy⟩)
    (let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (F i₀).zero_mem⟩) fun _ _ ⟨i₁, hy₁⟩ ⟨i₂, hy₂⟩ ↦ ?_
  exact (hchain i₁ i₂).elim (fun h12 ↦ ⟨i₂, (F i₂).add_mem (h12 hy₁) hy₂⟩)
    (fun h21 ↦ ⟨i₁, (F i₁).add_mem hy₁ (h21 hy₂)⟩)

private lemma exists_le_of_fg_le_iSup_of_chain {ι : Type*} [Nonempty ι]
    {F : ι → Submodule R M} (hchain : ∀ i j, F i ≤ F j ∨ F j ≤ F i)
    {Q : Submodule R M} (hQ : Q.FG) (hle : Q ≤ ⨆ i, F i) : ∃ i, Q ≤ F i := by
  induction Q, hQ using fg_induction with
  | singleton x =>
    obtain ⟨i, hi⟩ := exists_mem_of_mem_iSup_of_chain hchain (hle (mem_span_singleton_self x))
    exact ⟨i, (span_singleton_le_iff_mem x (F i)).mpr hi⟩
  | sup Q₁ Q₂ _ _ ih₁ ih₂ =>
    obtain ⟨i₁, hi₁⟩ := ih₁ (le_sup_left.trans hle)
    obtain ⟨i₂, hi₂⟩ := ih₂ (le_sup_right.trans hle)
    exact (hchain i₁ i₂).elim (fun h12 ↦ ⟨i₂, sup_le (hi₁.trans h12) hi₂⟩)
      (fun h21 ↦ ⟨i₁, sup_le hi₁ (hi₂.trans h21)⟩)

/-- Over a finitely generated module, the supremum of a nonempty chain of 2-absorbing submodules is
2-absorbing. -/
theorem IsTwoAbsorbing.iSup_of_chain_of_finite {ι : Type*} [Nonempty ι] [Module.Finite R M]
    {F : ι → Submodule R M} (hchain : ∀ i j, F i ≤ F j ∨ F j ≤ F i)
    (hF : ∀ i, (F i).IsTwoAbsorbing) : (⨆ i, F i).IsTwoAbsorbing := by
  refine ⟨fun htop ↦ ?_, fun {a b m} habm ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_le_of_fg_le_iSup_of_chain hchain Module.Finite.fg_top htop.symm.le
    exact (hF k).ne_top (top_unique hk)
  · obtain ⟨k, hk⟩ := exists_mem_of_mem_iSup_of_chain hchain habm
    rcases (hF k).mem_or_mem hk with hab | ham | hbm
    · exact Or.inl (colon_mono (le_iSup F k) Set.Subset.rfl hab)
    · exact Or.inr (Or.inl (mem_iSup_of_mem k ham))
    · exact Or.inr (Or.inr (mem_iSup_of_mem k hbm))

end CommRing

section Localization

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Algebra R S] [Module S N] [IsScalarTower R S N] {U : Submonoid R}
  [IsLocalization U S] {g : M →ₗ[R] N} [IsLocalizedModule U g]

variable (S g) in
/-- If `F.localized' S U g ≠ ⊤` for a 2-absorbing submodule $F$, then `F.localized' S U g` is
2-absorbing. -/
theorem IsTwoAbsorbing.isTwoAbsorbing_localized'_of_ne_top {F : Submodule R M}
    (hF : F.IsTwoAbsorbing) (hne : F.localized' S U g ≠ ⊤) :
    (F.localized' S U g).IsTwoAbsorbing := by
  refine ⟨hne, fun {s₁ s₂ z} hsz ↦ ?_⟩
  obtain ⟨a, u₁, rfl⟩ := IsLocalization.exists_mk'_eq U s₁
  obtain ⟨b, u₂, rfl⟩ := IsLocalization.exists_mk'_eq U s₂
  obtain ⟨⟨m, w⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U g z
  dsimp only [Function.uncurry_apply_pair] at hsz ⊢
  rw [← IsLocalization.mk'_mul, IsLocalizedModule.mk'_smul_mk' S, mk'_mem_localized'_iff] at hsz
  obtain ⟨v, hv⟩ := hsz
  rcases hF.mem_or_mem (smul_comm (v : R) (a * b) m ▸ hv) with hab | ham | hbm
  · left
    apply localized'_colon_univ_le F
    rw [Ideal.localized'_eq_map S U, ← IsLocalization.mk'_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff U]
    exact ⟨1, U.one_mem, by simpa only [one_mul] using hab⟩
  · right; left
    rw [IsLocalizedModule.mk'_smul_mk' S, mk'_mem_localized'_iff]
    exact ⟨v, by rwa [smul_comm (v : R) a m]⟩
  · right; right
    rw [IsLocalizedModule.mk'_smul_mk' S, mk'_mem_localized'_iff]
    exact ⟨v, by rwa [smul_comm (v : R) b m]⟩

variable (S g) in
/-- Over a finitely generated module $M$, `F.localized' S U g` is 2-absorbing whenever $F$ is
2-absorbing and $(F :_R M)$ is disjoint from $U$. -/
theorem IsTwoAbsorbing.isTwoAbsorbing_localized'_of_finite [Module.Finite R M] {F : Submodule R M}
    (hF : F.IsTwoAbsorbing) (hdisj : Disjoint (F.colon Set.univ : Set R) (U : Set R)) :
    (F.localized' S U g).IsTwoAbsorbing :=
  hF.isTwoAbsorbing_localized'_of_ne_top S g
    ((localized'_ne_top_iff_disjoint_colon_univ_of_finite S g).mpr hdisj)

/-- Descent of 2-absorbing submodules from `F.localized' S U g` when `F.zeroDivisorsOn` is disjoint
from $U$. -/
theorem isTwoAbsorbing_of_isTwoAbsorbing_localized' {F : Submodule R M}
    (hloc : (F.localized' S U g).IsTwoAbsorbing)
    (hdisj : Disjoint F.zeroDivisorsOn (U : Set R)) : F.IsTwoAbsorbing := by
  have hsat := (isSaturatedBy_def F U).mp (disjoint_zeroDivisorsOn_iff_isSaturatedBy.mp hdisj)
  have happly : ∀ x : M, g x ∈ F.localized' S U g ↔ x ∈ F := fun x ↦
    apply_mem_localized'_iff.trans ⟨fun ⟨v, hv⟩ ↦ hsat v.property hv,
      fun hx ↦ ⟨1, by simpa only [Submonoid.coe_one, one_smul] using hx⟩⟩
  refine ⟨fun htop ↦ hloc.ne_top (htop ▸ localized'_top S U g), fun {a b m} habm ↦ ?_⟩
  have hloc_mem : (algebraMap R S a * algebraMap R S b) • g m ∈ F.localized' S U g := by
    rw [← map_mul, algebraMap_smul, ← map_smul]
    exact apply_mem_localized'_of_mem habm
  rcases hloc.mem_or_mem hloc_mem with hab | ham | hbm
  · refine Or.inl (mem_colon_univ_iff.mpr fun x ↦ (happly ((a * b) • x)).mp ?_)
    rw [map_smul, ← algebraMap_smul S, map_mul]
    exact mem_colon_univ_iff.mp hab (g x)
  · rw [algebraMap_smul, ← map_smul, happly] at ham; exact Or.inr (Or.inl ham)
  · rw [algebraMap_smul, ← map_smul, happly] at hbm; exact Or.inr (Or.inr hbm)

end Localization

/-! ### Product module classifications -/

section PiProduct

variable {ι : Type*} {R M : ι → Type*} [∀ i, CommSemiring (R i)] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module (R i) (M i)]

/-- Coordinatewise product submodule $\prod_i F_i \le \prod_i M_i$ over $\prod_i R_i$. -/
def piSubmodule (F : ∀ i, Submodule (R i) (M i)) : Submodule (∀ i, R i) (∀ i, M i) where
  carrier := {m | ∀ i, m i ∈ F i}
  zero_mem' i := (F i).zero_mem
  add_mem' hx hy i := (F i).add_mem (hx i) (hy i)
  smul_mem' r _ hx i := (F i).smul_mem (r i) (hx i)

/-- Carrier characterization of `Submodule.piSubmodule`. -/
theorem piSubmodule_def (F : ∀ i, Submodule (R i) (M i)) :
    (piSubmodule F : Set (∀ i, M i)) = {m | ∀ i, m i ∈ F i} := rfl

/-- Coordinatewise membership characterization for `Submodule.piSubmodule`. -/
@[simp, grind =]
theorem mem_piSubmodule_iff {F : ∀ i, Submodule (R i) (M i)} {x : ∀ i, M i} :
    x ∈ piSubmodule F ↔ ∀ i, x i ∈ F i := Iff.rfl

/-- `Submodule.piSubmodule F` equals $\top$ if and only if $F_i = \top$ for every $i$. -/
@[simp, grind =]
theorem piSubmodule_eq_top_iff {F : ∀ i, Submodule (R i) (M i)} :
    piSubmodule F = ⊤ ↔ ∀ i, F i = ⊤ := by
  classical
  refine ⟨fun h i ↦ eq_top_iff'.mpr fun y ↦ ?_, fun h ↦ eq_top_iff'.mpr fun x i ↦ ?_⟩
  · have hmem : Function.update (0 : ∀ j, M j) i y ∈ piSubmodule F := h.symm ▸ mem_top
    simpa only [Function.update_self] using mem_piSubmodule_iff.mp hmem i
  · rw [h i]; exact mem_top

private lemma pi_smul_apply (r : ∀ i, R i) (x : ∀ i, M i) (i : ι) : (r • x) i = r i • x i := rfl

private lemma mem_colon_univ_piSubmodule_iff {F : ∀ i, Submodule (R i) (M i)} {r : ∀ i, R i} :
    r ∈ (piSubmodule F).colon Set.univ ↔ ∀ i, r i ∈ (F i).colon Set.univ := by
  classical
  simp only [mem_colon_univ_iff, mem_piSubmodule_iff, pi_smul_apply]
  refine ⟨fun h i y ↦ ?_, fun h x i ↦ h i (x i)⟩
  simpa only [Function.update_self] using h (Function.update (0 : ∀ j, M j) i y) i

private def piEvalSemilinear (i : ι) : (∀ j, M j) →ₛₗ[Pi.evalRingHom R i] M i :=
  { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma piEvalSemilinear_surjective (i : ι) :
    Function.Surjective (piEvalSemilinear (R := R) (M := M) i) := by
  classical exact fun y ↦ ⟨Function.update (0 : ∀ j, M j) i y, Function.update_self i y 0⟩

private lemma piEvalRingHom_surjective (i : ι) : Function.Surjective (Pi.evalRingHom R i) := by
  classical exact fun r ↦ ⟨Function.update (0 : ∀ j, R j) i r, Function.update_self i r 0⟩

private lemma piSubmodule_pair_or [DecidableEq ι] {F : ∀ i, Submodule (R i) (M i)}
    (hF : (piSubmodule F).IsTwoAbsorbing) {u v : ι} (huv : u ≠ v) {r : R u} {yu : M u}
    (hryu : r • yu ∈ F u) {yv : M v} (hyv : yv ∉ F v) :
    (∀ j, (Function.update (1 : ∀ i, R i) u r * Function.update (1 : ∀ i, R i) v 0) j ∈
      (F j).colon Set.univ) ∨ yu ∈ F u := by
  let m : ∀ i, M i := Function.update (Function.update 0 u yu) v yv
  let a : ∀ i, R i := Function.update 1 u r
  let b : ∀ i, R i := Function.update 1 v 0
  have habm : (a * b) • m ∈ piSubmodule F := mem_piSubmodule_iff.mpr fun i ↦ by
    by_cases hiv : i = v
    · subst hiv; simp [a, b, m]
    · by_cases hiu : i = u
      · subst hiu; simpa [pi_smul_apply, a, b, m, hiv] using hryu
      · simp [m, hiu, hiv]
  rcases hF.mem_or_mem habm with hab | ham | hbm
  · exact Or.inl (mem_colon_univ_piSubmodule_iff.mp hab)
  · have ham_v := mem_piSubmodule_iff.mp ham v
    simp only [pi_smul_apply, a, m, Function.update_of_ne huv.symm, Pi.one_apply,
      Function.update_self, one_smul] at ham_v
    exact (hyv ham_v).elim
  · exact Or.inr (by simpa [pi_smul_apply, b, m, huv] using mem_piSubmodule_iff.mp hbm u)

/-- Classification of 2-absorbing product submodules: `Submodule.piSubmodule F` is 2-absorbing if
and only if either $F_k$ is 2-absorbing at one coordinate $k$ with $F_j = \top$ for $j \neq k$, or
$F_{k_1}, F_{k_2}$ are prime at $k_1 \neq k_2$ with $F_j = \top$ for $j \notin \{k_1, k_2\}$. -/
theorem isTwoAbsorbing_piSubmodule_iff {F : ∀ i, Submodule (R i) (M i)} :
    (piSubmodule F).IsTwoAbsorbing ↔
      (∃ k, (F k).IsTwoAbsorbing ∧ ∀ j, j ≠ k → F j = ⊤) ∨
        (∃ k₁ k₂, k₁ ≠ k₂ ∧ (F k₁).IsPrime ∧ (F k₂).IsPrime ∧
          ∀ j, j ≠ k₁ → j ≠ k₂ → F j = ⊤) := by
  classical
  have hsingle_eq : ∀ k, (∀ j, j ≠ k → F j = ⊤) →
      piSubmodule F = (F k).comap (piEvalSemilinear k) := fun k hall ↦ by
    ext x; simp only [mem_piSubmodule_iff, mem_comap]
    exact ⟨fun h ↦ h k, fun h j ↦ if hj : j = k then hj ▸ h else (hall j hj).symm ▸ mem_top⟩
  constructor
  · intro hF
    have hex_ne : ∃ k₁, F k₁ ≠ ⊤ := by
      have hnot := mt piSubmodule_eq_top_iff.mpr hF.ne_top; push Not at hnot; exact hnot
    obtain ⟨k₁, hk₁⟩ := hex_ne
    by_cases hall₁ : ∀ j, j ≠ k₁ → F j = ⊤
    · exact Or.inl ⟨k₁, (isTwoAbsorbing_comap_iff_of_surjective (piEvalRingHom_surjective k₁)
        (piEvalSemilinear_surjective k₁)).mp (hsingle_eq k₁ hall₁ ▸ hF), hall₁⟩
    · right
      push Not at hall₁
      obtain ⟨k₂, hk₂_ne, hk₂⟩ := hall₁
      have hall₂ : ∀ j, j ≠ k₁ → j ≠ k₂ → F j = ⊤ := fun j hj₁ hj₂ ↦ by
        by_contra hj_ne
        have hy₁_ex : ∃ y₁, y₁ ∉ F k₁ := by by_contra! hall; exact hk₁ (eq_top_iff'.mpr hall)
        have hy₂_ex : ∃ y₂, y₂ ∉ F k₂ := by by_contra! hall; exact hk₂ (eq_top_iff'.mpr hall)
        obtain ⟨y₁, hy₁⟩ := hy₁_ex
        obtain ⟨y₂, hy₂⟩ := hy₂_ex
        have hcol := (piSubmodule_pair_or hF hk₂_ne.symm (r := 0)
          (by simp only [zero_smul, zero_mem]) hy₂).resolve_right hy₁ j
        simp only [Pi.mul_apply, Function.update_of_ne hj₁, Function.update_of_ne hj₂,
          Pi.one_apply, mul_one] at hcol
        exact hj_ne (eq_top_iff'.mpr fun y ↦
          by simpa only [one_smul] using mem_colon_univ_iff.mp hcol y)
      have hpr : ∀ u v : ι, u ≠ v → F u ≠ ⊤ → F v ≠ ⊤ → (F u).IsPrime :=
        fun u v huv hfu hfv ↦ by
          have hyv_ex : ∃ yv, yv ∉ F v := by by_contra! hall; exact hfv (eq_top_iff'.mpr hall)
          obtain ⟨yv, hyv⟩ := hyv_ex
          refine isPrime_iff.mpr ⟨hfu, fun {r yu} hryu ↦ ?_⟩
          exact (piSubmodule_pair_or hF huv hryu hyv).symm.imp id
            fun hcol ↦ by simpa [huv] using hcol u
      exact ⟨k₁, k₂, hk₂_ne.symm, hpr k₁ k₂ hk₂_ne.symm hk₁ hk₂, hpr k₂ k₁ hk₂_ne hk₂ hk₁, hall₂⟩
  · rintro (⟨k, hk, hall⟩ | ⟨k₁, k₂, _, hp₁, hp₂, hall⟩)
    · exact hsingle_eq k hall ▸ (isTwoAbsorbing_comap_iff_of_surjective
        (piEvalRingHom_surjective k) (piEvalSemilinear_surjective k)).mpr hk
    · have hinf : piSubmodule F =
          (F k₁).comap (piEvalSemilinear k₁) ⊓ (F k₂).comap (piEvalSemilinear k₂) := by
        ext x; simp only [mem_piSubmodule_iff, mem_inf, mem_comap]
        exact ⟨fun h ↦ ⟨h k₁, h k₂⟩, fun ⟨h₁, h₂⟩ j ↦
          if hj₁ : j = k₁ then hj₁ ▸ h₁
          else if hj₂ : j = k₂ then hj₂ ▸ h₂ else (hall j hj₁ hj₂).symm ▸ mem_top⟩
      rw [hinf]
      exact (isPrime_comap_semilinear_of_surjective (piEvalSemilinear_surjective k₁) hp₁)
        |>.inf_isTwoAbsorbing
          (isPrime_comap_semilinear_of_surjective (piEvalSemilinear_surjective k₂) hp₂)

end PiProduct

namespace ProdAction

/-- Scoped coordinatewise `(R₁ × R₂)`-module structure on `M₁ × M₂`. -/
scoped instance instModuleProdPair {R₁ R₂ M₁ M₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] :
    Module (R₁ × R₂) (M₁ × M₂) where
  smul r m := (r.1 • m.1, r.2 • m.2)
  one_smul m := Prod.ext (one_smul R₁ m.1) (one_smul R₂ m.2)
  mul_smul r s m := Prod.ext (mul_smul r.1 s.1 m.1) (mul_smul r.2 s.2 m.2)
  smul_zero r := Prod.ext (smul_zero r.1) (smul_zero r.2)
  smul_add r x y := Prod.ext (smul_add r.1 x.1 y.1) (smul_add r.2 x.2 y.2)
  add_smul r s m := Prod.ext (add_smul r.1 s.1 m.1) (add_smul r.2 s.2 m.2)
  zero_smul m := Prod.ext (zero_smul R₁ m.1) (zero_smul R₂ m.2)

end ProdAction

section BinaryProdPair

open scoped Submodule.ProdAction

variable {R₁ R₂ M₁ M₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]

private lemma fst_prodPair_smul (r : R₁ × R₂) (m : M₁ × M₂) : (r • m).1 = r.1 • m.1 := rfl

private lemma snd_prodPair_smul (r : R₁ × R₂) (m : M₁ × M₂) : (r • m).2 = r.2 • m.2 := rfl

/-- Product submodule $F_1 \times F_2 \le M_1 \times M_2$ over $R_1 \times R_2$. -/
def prodPair (F₁ : Submodule R₁ M₁) (F₂ : Submodule R₂ M₂) :
    Submodule (R₁ × R₂) (M₁ × M₂) where
  carrier := {m : M₁ × M₂ | m.1 ∈ F₁ ∧ m.2 ∈ F₂}
  zero_mem' := ⟨F₁.zero_mem, F₂.zero_mem⟩
  add_mem' hx hy := ⟨F₁.add_mem hx.1 hy.1, F₂.add_mem hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨F₁.smul_mem r.1 hx.1, F₂.smul_mem r.2 hx.2⟩

/-- Carrier characterization of `Submodule.prodPair`. -/
theorem prodPair_def (F₁ : Submodule R₁ M₁) (F₂ : Submodule R₂ M₂) :
    (F₁.prodPair F₂ : Set (M₁ × M₂)) = {m : M₁ × M₂ | m.1 ∈ F₁ ∧ m.2 ∈ F₂} := rfl

/-- Coordinatewise membership characterization for `Submodule.prodPair`. -/
@[simp, grind =]
theorem mem_prodPair_iff {F₁ : Submodule R₁ M₁} {F₂ : Submodule R₂ M₂} {x : M₁ × M₂} :
    x ∈ F₁.prodPair F₂ ↔ x.1 ∈ F₁ ∧ x.2 ∈ F₂ := Iff.rfl

private def fstProdSemilinear : (M₁ × M₂) →ₛₗ[RingHom.fst R₁ R₂] M₁ :=
  { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def sndProdSemilinear : (M₁ × M₂) →ₛₗ[RingHom.snd R₁ R₂] M₂ :=
  { toFun := Prod.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Classification of 2-absorbing binary product submodules: `F₁.prodPair F₂` is 2-absorbing over
$R_1 \times R_2$ iff $(F_1$ is 2-absorbing and $F_2 = \top)$, $(F_1 = \top$ and $F_2$ is
2-absorbing$)$, or both $F_1$ and $F_2$ are prime. -/
theorem isTwoAbsorbing_prodPair_iff {F₁ : Submodule R₁ M₁} {F₂ : Submodule R₂ M₂} :
    (F₁.prodPair F₂).IsTwoAbsorbing ↔
      (F₁.IsTwoAbsorbing ∧ F₂ = ⊤) ∨ (F₁ = ⊤ ∧ F₂.IsTwoAbsorbing) ∨
        (F₁.IsPrime ∧ F₂.IsPrime) := by
  have hfst_eq : F₁.prodPair (⊤ : Submodule R₂ M₂) = F₁.comap fstProdSemilinear := by
    ext x; simp; rfl
  have hsnd_eq : (⊤ : Submodule R₁ M₁).prodPair F₂ = F₂.comap sndProdSemilinear := by
    ext x; simp; rfl
  have hinf_eq : F₁.prodPair F₂ = F₁.comap fstProdSemilinear ⊓ F₂.comap sndProdSemilinear := rfl
  constructor
  · intro h
    by_cases h₂ : F₂ = ⊤
    · subst h₂
      exact Or.inl ⟨(isTwoAbsorbing_comap_iff_of_surjective Prod.fst_surjective
        Prod.fst_surjective).mp (hfst_eq ▸ h), rfl⟩
    · by_cases h₁ : F₁ = ⊤
      · subst h₁
        exact Or.inr (Or.inl ⟨rfl, (isTwoAbsorbing_comap_iff_of_surjective Prod.snd_surjective
          Prod.snd_surjective).mp (hsnd_eq ▸ h)⟩)
      · right; right
        have hy₁_ex : ∃ y₁, y₁ ∉ F₁ := by by_contra! hall; exact h₁ (eq_top_iff'.mpr hall)
        have hy₂_ex : ∃ y₂, y₂ ∉ F₂ := by by_contra! hall; exact h₂ (eq_top_iff'.mpr hall)
        obtain ⟨y₁, hy₁⟩ := hy₁_ex
        obtain ⟨y₂, hy₂⟩ := hy₂_ex
        refine ⟨isPrime_iff.mpr ⟨h₁, fun {r₁ x₁} hr₁ ↦ ?_⟩,
          isPrime_iff.mpr ⟨h₂, fun {r₂ x₂} hr₂ ↦ ?_⟩⟩
        · have habm : (((r₁, (1 : R₂)) * (1, 0)) • (x₁, y₂) : M₁ × M₂) ∈ F₁.prodPair F₂ :=
            ⟨by simpa only [fst_prodPair_smul, Prod.fst_mul, mul_one] using hr₁,
              by simp [snd_prodPair_smul]⟩
          rcases h.mem_or_mem habm with hab | ham | hbm
          · refine Or.inr (mem_colon_univ_iff.mpr fun z₁ ↦ ?_)
            simpa only [fst_prodPair_smul, Prod.fst_mul, mul_one] using
              (mem_colon_univ_iff.mp hab (z₁, 0)).1
          · exact (hy₂ (by simpa only [snd_prodPair_smul, one_smul] using ham.2)).elim
          · exact Or.inl (by simpa only [fst_prodPair_smul, one_smul] using hbm.1)
        · have habm : ((((1 : R₁), r₂) * (0, 1)) • (y₁, x₂) : M₁ × M₂) ∈ F₁.prodPair F₂ :=
            ⟨by simp [fst_prodPair_smul],
              by simpa only [snd_prodPair_smul, Prod.snd_mul, mul_one] using hr₂⟩
          rcases h.mem_or_mem habm with hab | ham | hbm
          · refine Or.inr (mem_colon_univ_iff.mpr fun z₂ ↦ ?_)
            simpa only [snd_prodPair_smul, Prod.snd_mul, mul_one] using
              (mem_colon_univ_iff.mp hab (0, z₂)).2
          · exact (hy₁ (by simpa only [fst_prodPair_smul, one_smul] using ham.1)).elim
          · exact Or.inl (by simpa only [snd_prodPair_smul, one_smul] using hbm.2)
  · rintro (⟨h₁, rfl⟩ | ⟨rfl, h₂⟩ | ⟨hp₁, hp₂⟩)
    · exact hfst_eq ▸ (isTwoAbsorbing_comap_iff_of_surjective Prod.fst_surjective
        Prod.fst_surjective).mpr h₁
    · exact hsnd_eq ▸ (isTwoAbsorbing_comap_iff_of_surjective Prod.snd_surjective
        Prod.snd_surjective).mpr h₂
    · rw [hinf_eq]
      exact (isPrime_comap_semilinear_of_surjective Prod.fst_surjective hp₁).inf_isTwoAbsorbing
        (isPrime_comap_semilinear_of_surjective Prod.snd_surjective hp₂)

end BinaryProdPair

/-! ### Concrete separating witnesses over `ℤ` and quotients -/

section Witnesses

open scoped Submodule.ProdAction

private lemma quotient_span_six_mk_eq_zero_iff (k : ℤ) :
    Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) k = 0 ↔ (6 : ℤ) ∣ k := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- The submodule $4\mathbb{Z} \le \mathbb{Z}$ is 2-absorbing (yet not prime). -/
theorem isTwoAbsorbing_span_singleton_four_int : (span ℤ {(4 : ℤ)}).IsTwoAbsorbing := by
  have hp : (span ℤ {(4 : ℤ)}).IsPPrimary (span ℤ {(2 : ℤ)}) :=
    ⟨isPrimary_span_singleton_four_int, radical_colon_univ_span_singleton_four_int⟩
  refine hp.isTwoAbsorbing_of_pow_le ?_
  rw [colon_univ, Ideal.span_singleton_pow]; norm_num

/-- The submodule $6\mathbb{Z} \le \mathbb{Z}$ is 2-absorbing as $2\mathbb{Z} \cap 3\mathbb{Z}$. -/
theorem isTwoAbsorbing_span_singleton_six_int : (span ℤ {(6 : ℤ)}).IsTwoAbsorbing := by
  have hp₃ : (span ℤ {(3 : ℤ)}).IsPrime := IsPrime.of_isCoatom
    (Ideal.isMaximal_def.mp
      (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible))
  have heq : span ℤ {(6 : ℤ)} = span ℤ {(2 : ℤ)} ⊓ span ℤ {(3 : ℤ)} := by
    ext x; simp only [mem_inf, Ideal.mem_span_singleton]; omega
  exact heq ▸ isPrime_span_singleton_two_int.inf_isTwoAbsorbing hp₃

/-- The submodule $12\mathbb{Z} \le \mathbb{Z}$ is not 2-absorbing. -/
theorem not_isTwoAbsorbing_span_singleton_twelve_int : ¬ (span ℤ {(12 : ℤ)}).IsTwoAbsorbing := by
  intro h
  rcases h.mem_or_mem (a := 2) (b := 2) (m := 3) (mem_span_singleton_self 12) with h4 | h6 | h6
  · rw [colon_univ, Ideal.mem_span_singleton] at h4; exact absurd h4 (by decide)
  · exact absurd (Ideal.mem_span_singleton.mp h6) (by decide)
  · exact absurd (Ideal.mem_span_singleton.mp h6) (by decide)

/-- The zero $\mathbb{Z}$-submodule $\bot \le \mathbb{Z} / 30\mathbb{Z}$ is not 2-absorbing. -/
theorem not_isTwoAbsorbing_bot_quotient_span_thirty_int :
    ¬ (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(30 : ℤ)})).IsTwoAbsorbing := by
  rw [isTwoAbsorbing_bot_quotient_iff]
  intro h
  rcases h.mem_or_mem (a := 2) (b := 3) (m := 5) (mem_span_singleton_self 30) with h6 | h10 | h15
  · rw [colon_univ, Ideal.mem_span_singleton] at h6; exact absurd h6 (by decide)
  · exact absurd (Ideal.mem_span_singleton.mp h10) (by decide)
  · exact absurd (Ideal.mem_span_singleton.mp h15) (by decide)

/-- Viewing $\mathbb{Z} \times (\mathbb{Z} / 6\mathbb{Z})$ as a $\mathbb{Z}$-module, $\bot$ is not
2-absorbing, although $\bot \le \mathbb{Z}$ and $\bot \le \mathbb{Z} / 6\mathbb{Z}$ are. -/
theorem not_isTwoAbsorbing_bot_prod_int_quotient_six :
    ¬ (⊥ : Submodule ℤ (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)}))).IsTwoAbsorbing := by
  intro h
  let m : ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)}) := (0, Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 1)
  have hm : ((2 : ℤ) * 3) • m ∈ (⊥ : Submodule ℤ (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)}))) :=
    (mem_bot ℤ).mpr (Prod.ext (by simp [m]) ((quotient_span_six_mk_eq_zero_iff 6).mpr dvd_rfl))
  rcases h.mem_or_mem hm with h6 | h2 | h3
  · have hzero : (6 : ℤ) = 0 := congrArg Prod.fst ((mem_bot ℤ).mp (mem_colon_univ_iff.mp h6 (1, 0)))
    omega
  · exact absurd ((quotient_span_six_mk_eq_zero_iff 2).mp (congrArg Prod.snd ((mem_bot ℤ).mp h2)))
      (by decide)
  · exact absurd ((quotient_span_six_mk_eq_zero_iff 3).mp (congrArg Prod.snd ((mem_bot ℤ).mp h3)))
      (by decide)

/-- Over $\mathbb{Z} \times (\mathbb{Z} / 6\mathbb{Z})$, `⊥.prodPair ⊥` is not 2-absorbing because
$\bot \le \mathbb{Z} / 6\mathbb{Z}$ is not prime. -/
theorem not_isTwoAbsorbing_prodPair_bot_int_quotient_six :
    ¬ (prodPair (R₁ := ℤ) (R₂ := ℤ ⧸ Ideal.span {(6 : ℤ)})
        (⊥ : Submodule ℤ ℤ)
        (⊥ : Submodule (ℤ ⧸ Ideal.span {(6 : ℤ)}) (ℤ ⧸ Ideal.span {(6 : ℤ)}))).IsTwoAbsorbing := by
  rw [isTwoAbsorbing_prodPair_iff]
  rintro (⟨_, htop₂⟩ | ⟨htop₁, _⟩ | ⟨_, hp₂⟩)
  · have h1 : (1 : ℤ ⧸ Ideal.span {(6 : ℤ)}) ∈
        (⊥ : Submodule (ℤ ⧸ Ideal.span {(6 : ℤ)}) (ℤ ⧸ Ideal.span {(6 : ℤ)})) :=
      htop₂.symm ▸ mem_top
    exact absurd ((quotient_span_six_mk_eq_zero_iff 1).mp ((mem_bot _).mp h1)) (by decide)
  · exact absurd ((mem_bot ℤ).mp (htop₁.symm ▸ mem_top : (1 : ℤ) ∈ (⊥ : Submodule ℤ ℤ))) (by decide)
  · rw [isPrime_iff_idealIsPrime] at hp₂
    have hmul : Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 2 *
        Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 3 ∈ (⊥ : Ideal (ℤ ⧸ Ideal.span {(6 : ℤ)})) := by
      rw [Ideal.mem_bot, ← map_mul, quotient_span_six_mk_eq_zero_iff]; decide
    rcases hp₂.mem_or_mem hmul with h2 | h3
    · exact absurd ((quotient_span_six_mk_eq_zero_iff 2).mp (Ideal.mem_bot.mp h2)) (by decide)
    · exact absurd ((quotient_span_six_mk_eq_zero_iff 3).mp (Ideal.mem_bot.mp h3)) (by decide)

end Witnesses

end Submodule
