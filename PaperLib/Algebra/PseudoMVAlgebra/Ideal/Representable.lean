module

public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection
import Mathlib.Order.Zorn

/-!
# Polar Ideals and Dvurečenskij's Representability Theory for Pseudo MV-Algebras

This module develops polar ideals (`PseudoMVIdeal.polar`, `PseudoMVIdeal.principalPolar`) and
representable pseudo MV-algebras (`PseudoMVAlgebra.IsRepresentablePseudoMV`) for
Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`), establishing Dvurečenskij's six-way
`List.TFAE` characterization of representability, variety closure under isomorphisms, subalgebras,
direct products, surjective homomorphisms, and normal quotients, unique extraction of roots on
representable models, bridges with representable/linearly-ordered/abelian $\ell$-groups via
`UnitIntervalPseudoMV`, and positive and negative witnesses.

## Main declarations

- `PseudoMVIdeal.polar`, `PseudoMVIdeal.principalPolar`, `PseudoMVIdeal.polar_span`,
  `PseudoMVIdeal.principal_inf_principalPolar`, `PseudoMVIdeal.gc_polar`: polar and principal
  polar ideals, invariance under `span`, disjointness $\langle a \rangle \sqcap a^\perp = \{0\}$,
  and antitone Galois connection.
- `PseudoMVAlgebra.IsRepresentablePseudoMV`, `PseudoMVAlgebra.primeNormalQuotientPi`,
  `PseudoMVAlgebra.isRepresentablePseudoMV_tfae`: representable pseudo MV-algebras
  ($\bigcap (\mathrm{Spec}(M) \cap \mathcal{N}(M)) = \{0\}$), canonical evaluation homomorphism
  into prime normal quotients, and Dvurečenskij's 6-way `List.TFAE` equivalence (including
  equational identities $(x \odot y^-) \sqcap (x^\sim \odot y) = 0$ and
  $((y^-)^- \oplus x^-) \sqcup (y^- \oplus x) = 1$, subdirect chain embeddability, and normality
  of all polar and principal polar ideals).
- `PseudoMVEquiv.isRepresentablePseudoMV_iff`, `PseudoMVSubalgebra.isRepresentablePseudoMV`,
  `PseudoMVAlgebra.IsRepresentablePseudoMV.prod`, `PseudoMVAlgebra.IsRepresentablePseudoMV.pi`,
  `PseudoMVAlgebra.IsRepresentablePseudoMV.of_surjective`,
  `PseudoMVIdeal.isRepresentablePseudoMV_quotient`,
  `PseudoMVAlgebra.IsRepresentablePseudoMV.hasUniqueRoots`: variety closure and unique extraction
  of roots.
- `PseudoMVAlgebra.isRepresentablePseudoMV_of_add_comm`,
  `MVAlgebra.isRepresentablePseudoMV`, `PseudoMVAlgebra.IsPseudoMVChain.isRepresentablePseudoMV`,
  `UnitIntervalPseudoMV.isRepresentablePseudoMV_of_isRepresentableLatticeGroup`,
  `UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV`,
  `UnitIntervalPseudoMV.isRepresentablePseudoMV_of_total`,
  `UnitIntervalPseudoMV.isRepresentablePseudoMV_of_addComm`,
  `PseudoMVAlgebra.TwistChang.not_isRepresentablePseudoMV`: positive theorems and negative witness
  on `TwistChang`.
-/

@[expose] public section

section PolarIdeals

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- Polar ideal $S^\perp = \{x \in M \mid \forall a \in S,\; x \sqcap a = 0\}$ of a subset
`S : Set M`. -/
def polar (S : Set M) : PseudoMVIdeal M where
  carrier := {x : M | ∀ a ∈ S, x ⊓ a = 0}
  zero_mem' a _ := inf_eq_left.mpr (PseudoMVAlgebra.zero_le a)
  add_mem' {x y} hx hy a ha := by
    obtain ⟨u, v, hux, hvy, heq⟩ :=
      PseudoMVAlgebra.exists_add_of_le_add (inf_le_left : (x + y) ⊓ a ≤ x + y)
    have hua : u ≤ a := (PseudoMVAlgebra.le_add_right u v).trans (heq ▸ inf_le_right)
    have hva : v ≤ a := (PseudoMVAlgebra.le_add_left u v).trans (heq ▸ inf_le_right)
    have hu0 : u = 0 :=
      (PseudoMVAlgebra.le_zero_iff u).mp ((le_inf hux hua).trans_eq (hx a ha))
    have hv0 : v = 0 :=
      (PseudoMVAlgebra.le_zero_iff v).mp ((le_inf hvy hva).trans_eq (hy a ha))
    rw [heq, hu0, hv0, add_zero]
  mem_of_le' {x y} hyx hx a ha :=
    (PseudoMVAlgebra.le_zero_iff _).mp ((inf_le_inf_right a hyx).trans_eq (hx a ha))

/-- Membership characterization for the polar ideal `polar S`. -/
@[simp, grind =]
theorem mem_polar {S : Set M} {x : M} :
    x ∈ polar S ↔ ∀ a ∈ S, x ⊓ a = 0 := Iff.rfl

/-- Definitional equality for the underlying carrier of `polar S`. -/
lemma polar_def (S : Set M) :
    (polar S : Set M) = {x : M | ∀ a ∈ S, x ⊓ a = 0} := rfl

/-- Principal polar ideal $a^\perp = \{a\}^\perp = \{x \in M \mid x \sqcap a = 0\}$ of an element
`a : M`. -/
def principalPolar (a : M) : PseudoMVIdeal M :=
  polar {a}

/-- Definitional equality `principalPolar a = polar {a}`. -/
lemma principalPolar_def (a : M) : principalPolar a = polar {a} := rfl

/-- Membership characterization for the principal polar ideal `principalPolar a`. -/
@[simp, grind =]
theorem mem_principalPolar {a x : M} :
    x ∈ principalPolar a ↔ x ⊓ a = 0 := by
  simp [principalPolar_def]

/-- The polar of the empty set is the top ideal `⊤`. -/
@[simp]
theorem polar_empty : polar (∅ : Set M) = ⊤ :=
  ext fun _ ↦ by simp

/-- The principal polar of `0` is the top ideal `⊤`. -/
@[simp]
theorem principalPolar_zero : principalPolar (0 : M) = ⊤ :=
  ext fun _ ↦ by simp

/-- The principal polar of `1` is the bottom ideal `⊥`. -/
@[simp]
theorem principalPolar_one : principalPolar (1 : M) = ⊥ :=
  ext fun _ ↦ by simp

/-- Every polar `polar S` equals the intersection $\bigcap_{a \in S} a^\perp$ of principal
polars. -/
theorem polar_eq_iInf_principalPolar (S : Set M) :
    polar S = ⨅ a : S, principalPolar a.val :=
  ext fun x ↦ by simp [mem_iInf]

/-- Symmetric antitone Galois connection for polar ideals:
$S \subseteq T^\perp \iff T \subseteq S^\perp$. -/
theorem subset_polar_iff {S T : Set M} :
    S ⊆ (polar T : Set M) ↔ T ⊆ (polar S : Set M) := by
  refine ⟨fun h t ht s hs ↦ ?_, fun h s hs t ht ↦ ?_⟩
  · rw [inf_comm]; exact h hs t ht
  · rw [inf_comm]; exact h ht s hs

/-- Bundled antitone Galois connection of the polar operator on `Set M`. -/
theorem gc_polar :
    GaloisConnection
      (fun S : Set M ↦ OrderDual.toDual (polar S : Set M))
      (fun T : (Set M)ᵒᵈ ↦ (polar (OrderDual.ofDual T) : Set M)) :=
  fun _ _ ↦ subset_polar_iff.symm

/-- Polar of the generated ideal equals the polar of the generating set:
$\langle S \rangle^\perp = S^\perp$. -/
@[simp]
theorem polar_span (S : Set M) : polar (span S : Set M) = polar S := by
  refine le_antisymm (fun x hx a ha ↦ hx a (subset_span S ha)) (fun x hx z hz ↦ ?_)
  have hz' : z ∈ (polar {x} : PseudoMVIdeal M) := by
    have hsub : S ⊆ (polar {x} : Set M) := fun a ha b hb ↦ by
      rw [Set.mem_singleton_iff.mp hb, inf_comm]
      exact hx a ha
    exact (span_le.mpr hsub) hz
  simpa [inf_comm] using hz' x (Set.mem_singleton x)

/-- Disjointness of a principal ideal and its principal polar:
$\langle a \rangle \sqcap a^\perp = \{0\}$. -/
@[simp]
theorem principal_inf_principalPolar (a : M) :
    principal a ⊓ principalPolar a = ⊥ := by
  refine le_antisymm (fun x ⟨hxa, hxpol⟩ ↦ ?_) bot_le
  have hsub : principal x ⊓ principal a ≤ ⊥ := by
    rw [principal_inf, mem_principalPolar.mp hxpol, principal_zero]
  exact hsub ⟨mem_principal_self x, hxa⟩

end PseudoMVIdeal

end PolarIdeals

section RepresentableDefinitionsAndTFAE

universe u

namespace PseudoMVAlgebra

/-- Instance equipping `{P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}` with `IsNormalClass`. -/
instance instIsNormalClassPrimeNormalSubtype {M : Type u} [PseudoMVAlgebra M]
    (P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}) :
    P.val.IsNormalClass := ⟨P.property.2⟩

/-- A Georgescu–Iorgulescu pseudo MV-algebra `M` is *representable* if the intersection of all
prime normal ideals of `M` equals `⊥ = {0}`. -/
def IsRepresentablePseudoMV (M : Type u) [PseudoMVAlgebra M] : Prop :=
  sInf {P : PseudoMVIdeal M | P.IsPrime ∧ P.IsNormal} = ⊥

/-- Unfolding characterization of `IsRepresentablePseudoMV`. -/
@[simp, grind =]
theorem isRepresentablePseudoMV_iff (M : Type u) [PseudoMVAlgebra M] :
    IsRepresentablePseudoMV M ↔
      sInf {P : PseudoMVIdeal M | P.IsPrime ∧ P.IsNormal} = ⊥ := Iff.rfl

/-- Canonical subdirect evaluation homomorphism
$\sigma_M : M \to \prod_{P \in \mathrm{Spec}(M) \cap \mathcal{N}(M)} M / P$. -/
def primeNormalQuotientPi (M : Type u) [PseudoMVAlgebra M] :
    PseudoMVHom M
      (∀ P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}, P.val.Quotient) :=
  PseudoMVHom.pi fun P ↦ P.val.quotientMkHom

/-- Coordinate evaluation of `primeNormalQuotientPi M` at a prime normal ideal `P`. -/
@[simp, grind =]
lemma primeNormalQuotientPi_apply {M : Type u} [PseudoMVAlgebra M] (x : M)
    (P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}) :
    primeNormalQuotientPi M x P = P.val.quotientMk x := rfl

/-- Definitional equality for `primeNormalQuotientPi M`. -/
lemma primeNormalQuotientPi_def (M : Type u) [PseudoMVAlgebra M] :
    primeNormalQuotientPi M = PseudoMVHom.pi fun P ↦ P.val.quotientMkHom := rfl

/-- Each factor `P.1.Quotient` of `primeNormalQuotientPi M` is a pseudo MV-chain. -/
theorem isPseudoMVChain_primeNormalQuotient {M : Type u} [PseudoMVAlgebra M]
    (P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}) :
    IsPseudoMVChain P.val.Quotient :=
  (P.val.isPseudoMVChain_quotient_iff_isPrime).mpr P.property.1

/-- Kernel of `primeNormalQuotientPi M` equals $\bigcap (\mathrm{Spec}(M) \cap \mathcal{N}(M))$. -/
theorem ker_primeNormalQuotientPi (M : Type u) [PseudoMVAlgebra M] :
    (primeNormalQuotientPi M).ker =
      sInf {P : PseudoMVIdeal M | P.IsPrime ∧ P.IsNormal} := by
  ext x
  rw [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_sInf, funext_iff]
  refine ⟨fun h P hP ↦ ?_, fun h P ↦ ?_⟩
  · let _ : P.IsNormalClass := ⟨hP.2⟩
    exact P.quotientMk_eq_zero_iff.mp (h ⟨P, hP⟩)
  · exact P.val.quotientMk_eq_zero_iff.mpr (h P.val P.property)

/-- Equational join form of Dvurečenskij's representability identity:
$(x \odot y^-) \sqcap (x^\sim \odot y) = 0 \iff ((y^-)^- \oplus x^-) \sqcup (y^- \oplus x) = 1$
for all $x, y \in M$. -/
theorem forall_pSubL_inf_pSubR_eq_zero_iff_sup_eq_one {M : Type u} [PseudoMVAlgebra M] :
    (∀ x y : M, pSubL x y ⊓ pSubR y x = 0) ↔
      ∀ x y : M, (pNegL (pNegL y) + pNegL x) ⊔ (pNegL y + x) = 1 := by
  refine forall₂_congr fun x y ↦ ?_
  rw [← pNegL_eq_one_iff, pNegL_inf, pSubL_def, pNegL_pMul, pSubR_def, pNegL_pMul,
    pNegL_pNegR_eq]

private lemma pSubL_inf_pSubR_eq_zero_of_le_total {M : Type u} [PseudoMVAlgebra M]
    (htot : ∀ a b : M, a ≤ b ∨ b ≤ a) (x y : M) :
    pSubL x y ⊓ pSubR y x = 0 := by
  rcases htot x y with hle | hle
  · have h0 : pSubL x y = 0 := (le_iff_pMul_pNegL_eq_zero x y).mp hle
    rw [h0, inf_eq_left.mpr (zero_le _)]
  · have h0 : pSubR y x = 0 := (le_iff_pNegR_pMul_eq_zero y x).mp hle
    rw [h0, inf_eq_right.mpr (zero_le _)]

private lemma isPrime_of_comap_chain {M N : Type u} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (φ : PseudoMVHom M N) (hN : IsPseudoMVChain N) :
    φ.ker.IsPrime := by
  rw [PseudoMVIdeal.isPrime_iff_pSubL_mem_or]
  refine ⟨fun h1 ↦ hN.one_ne_zero ((map_one φ).symm.trans h1), fun x y ↦ ?_⟩
  rcases hN.le_total (φ x) (φ y) with hle | hle
  · left
    rw [PseudoMVHom.mem_ker, map_pSubL, pSubL_def, ← le_iff_pMul_pNegL_eq_zero]
    exact hle
  · right
    rw [PseudoMVHom.mem_ker, map_pSubL, pSubL_def, ← le_iff_pMul_pNegL_eq_zero]
    exact hle

private lemma principalPolar_normal_of_eq {M : Type u} [PseudoMVAlgebra M]
    (heq : ∀ x y : M, pSubL x y ⊓ pSubR y x = 0) (a : M) :
    (PseudoMVIdeal.principalPolar a).IsNormal := by
  let G := UniversalGroup M
  let u := universalUnit M
  have hu : Order.IsStrongOrderUnit u := isStrongOrderUnit_universalUnit M
  let ev := universalUnitIntervalEquiv M
  have heq_γ : ∀ x y : UnitIntervalPseudoMV G u, pSubL x y ⊓ pSubR y x = 0 := fun x y ↦ by
    apply EquivLike.injective ev.symm
    rw [map_inf, map_pSubL, map_pSubR, map_zero]
    exact heq (ev.symm x) (ev.symm y)
  have _ : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff hu).mpr heq_γ
  let P_G : AddSubgroup G := AddSubgroup.polar {(ev a).val}
  let π := (UnitIntervalPseudoMV.quotientMkHom (u := u) P_G).comp ev.toPseudoMVHom
  have hker_eq : PseudoMVIdeal.principalPolar a = π.ker := by
    ext x
    rw [PseudoMVIdeal.mem_principalPolar, PseudoMVHom.mem_ker, PseudoMVHom.comp_apply,
      PseudoMVEquiv.toPseudoMVHom_apply, UnitIntervalPseudoMV.quotientMkHom_eq_zero_iff,
      AddSubgroup.mem_polar_iff]
    refine ⟨fun h0 t ht ↦ ?_, fun hpol ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp ht, abs_of_nonneg (ev x).val_nonneg,
        abs_of_nonneg (ev a).val_nonneg, ← UnitIntervalPseudoMV.val_inf, ← map_inf, h0,
        map_zero, UnitIntervalPseudoMV.val_zero]
    · have h0 := hpol (ev a).val (Set.mem_singleton _)
      rw [abs_of_nonneg (ev x).val_nonneg, abs_of_nonneg (ev a).val_nonneg,
        ← UnitIntervalPseudoMV.val_inf, ← map_inf, ← UnitIntervalPseudoMV.val_zero (u := u),
        ← map_zero ev] at h0
      exact EquivLike.injective ev (UnitIntervalPseudoMV.ext h0)
  rw [hker_eq]
  exact π.isNormal_ker

private lemma exists_prime_normal_notMem_of_principalPolar_normal {M : Type u} [PseudoMVAlgebra M]
    (hpol : ∀ a : M, (PseudoMVIdeal.principalPolar a).IsNormal) {x : M} (hx0 : x ≠ 0) :
    ∃ P : PseudoMVIdeal M, P.IsPrime ∧ P.IsNormal ∧ x ∉ P := by
  have hx_bot : x ∉ (⊥ : PseudoMVIdeal M) := by rwa [PseudoMVIdeal.mem_bot]
  obtain ⟨Q, hQprime, _, hxQ⟩ := PseudoMVIdeal.exists_isPrime_le_and_notMem ⊥ hx_bot
  let S : Set (Set M) := {K : Set M | ∃ P : PseudoMVIdeal M, P.IsPrime ∧ P ≤ Q ∧ K = (P : Set M)ᶜ}
  obtain ⟨K₀, _, hKmax⟩ := zorn_subset_nonempty S
    (fun c hc hchain hne ↦ by
      obtain ⟨K₁, hK₁c⟩ := hne
      obtain ⟨P₁, hP₁prime, hP₁Q, rfl⟩ := hc hK₁c
      let P_inf : PseudoMVIdeal M :=
        sInf {P : PseudoMVIdeal M | P.IsPrime ∧ P ≤ Q ∧ (P : Set M)ᶜ ∈ c}
      have hP₁_mem : P₁ ∈ {P : PseudoMVIdeal M | P.IsPrime ∧ P ≤ Q ∧ (P : Set M)ᶜ ∈ c} :=
        ⟨hP₁prime, hP₁Q, hK₁c⟩
      have hP_inf_le : P_inf ≤ Q := (sInf_le hP₁_mem).trans hP₁Q
      have hP_inf_prime : P_inf.IsPrime := by
        refine ⟨fun htop ↦ hP₁prime.ne_top (eq_top_iff.mpr (htop ▸ sInf_le hP₁_mem)),
          fun u v huv ↦ ?_⟩
        by_contra! hnot
        obtain ⟨hu, hv⟩ := hnot
        rw [PseudoMVIdeal.mem_sInf] at hu hv
        push Not at hu hv
        obtain ⟨Pa, ⟨hPap, hPaQ, hPac⟩, huPa⟩ := hu
        obtain ⟨Pb, ⟨hPbp, hPbQ, hPbc⟩, hvPb⟩ := hv
        rcases hchain.total hPac hPbc with hsub | hsub
        · have hPb_le_Pa : Pb ≤ Pa := Set.compl_subset_compl.mp hsub
          rcases hPbp.mem_or_mem (PseudoMVIdeal.mem_sInf.mp huv Pb ⟨hPbp, hPbQ, hPbc⟩) with h | h
          · exact huPa (hPb_le_Pa h)
          · exact hvPb h
        · have hPa_le_Pb : Pa ≤ Pb := Set.compl_subset_compl.mp hsub
          rcases hPap.mem_or_mem (PseudoMVIdeal.mem_sInf.mp huv Pa ⟨hPap, hPaQ, hPac⟩) with h | h
          · exact huPa h
          · exact hvPb (hPa_le_Pb h)
      have hub_sub : ∀ K ∈ c, K ⊆ (P_inf : Set M)ᶜ := by
        intro K hKc w hwK hwP
        obtain ⟨Pa, hPap, hPaQ, rfl⟩ := hc hKc
        exact hwK (PseudoMVIdeal.mem_sInf.mp hwP Pa ⟨hPap, hPaQ, hKc⟩)
      exact ⟨(P_inf : Set M)ᶜ, ⟨P_inf, hP_inf_prime, hP_inf_le, rfl⟩, hub_sub⟩)
    (Q : Set M)ᶜ ⟨Q, hQprime, le_rfl, rfl⟩
  obtain ⟨P₀, hP₀prime, hP₀Q, rfl⟩ := hKmax.prop
  have hxP₀ : x ∉ P₀ := fun hxmem ↦ hxQ (hP₀Q hxmem)
  let I₀ : PseudoMVIdeal M :=
    { carrier := {w : M | ∃ b ∉ P₀, w ⊓ b = 0}
      zero_mem' := ⟨1, hP₀prime.isProper, inf_eq_left.mpr (zero_le 1)⟩
      add_mem' := by
        rintro u v ⟨b₁, hb₁, hu₁⟩ ⟨b₂, hb₂, hv₂⟩
        have hb₁₂ : b₁ ⊓ b₂ ∉ P₀ := fun h ↦ (hP₀prime.mem_or_mem h).elim hb₁ hb₂
        have hu_mem : u ∈ PseudoMVIdeal.principalPolar (b₁ ⊓ b₂) := by
          rw [PseudoMVIdeal.mem_principalPolar]
          exact (le_zero_iff _).mp ((inf_le_inf_left u inf_le_left).trans_eq hu₁)
        have hv_mem : v ∈ PseudoMVIdeal.principalPolar (b₁ ⊓ b₂) := by
          rw [PseudoMVIdeal.mem_principalPolar]
          exact (le_zero_iff _).mp ((inf_le_inf_left v inf_le_right).trans_eq hv₂)
        exact ⟨b₁ ⊓ b₂, hb₁₂, PseudoMVIdeal.mem_principalPolar.mp (add_mem hu_mem hv_mem)⟩
      mem_of_le' := by
        rintro u v hvu ⟨b, hb, hub⟩
        exact ⟨b, hb, (le_zero_iff _).mp ((inf_le_inf_right b hvu).trans_eq hub)⟩ }
  have hI₀_le_P₀ : I₀ ≤ P₀ := fun w ⟨b, hbP₀, hwb⟩ ↦
    (hP₀prime.mem_or_mem (hwb ▸ zero_mem P₀)).resolve_right hbP₀
  have hchar : ∀ z : M, z ∈ P₀ ↔ ∃ b ∉ P₀, z ∈ PseudoMVIdeal.principalPolar b := by
    intro z
    refine ⟨fun hzP₀ ↦ ?_, fun ⟨b, hbP₀, hzb⟩ ↦
      hI₀_le_P₀ ⟨b, hbP₀, PseudoMVIdeal.mem_principalPolar.mp hzb⟩⟩
    by_contra! hall
    let D : Set M := {t : M | ∃ b ∉ P₀, t = z ⊓ b}
    let T : Set (PseudoMVIdeal M) := {J : PseudoMVIdeal M | I₀ ≤ J ∧ Disjoint (J : Set M) D}
    have hI₀_T : I₀ ∈ T := by
      refine ⟨le_rfl, Set.disjoint_left.mpr ?_⟩
      rintro t ⟨b₁, hb₁, htb₁⟩ ⟨b₂, hb₂, rfl⟩
      have hb₁₂ : b₁ ⊓ b₂ ∉ P₀ := fun h ↦ (hP₀prime.mem_or_mem h).elim hb₁ hb₂
      have hzb : z ⊓ (b₁ ⊓ b₂) = 0 := by
        calc z ⊓ (b₁ ⊓ b₂) = (z ⊓ b₂) ⊓ b₁ := by ac_rfl
          _ = 0 := htb₁
      exact hall (b₁ ⊓ b₂) hb₁₂ (PseudoMVIdeal.mem_principalPolar.mpr hzb)
    obtain ⟨R, _, hRmax⟩ := zorn_le_nonempty₀ T
      (fun c hc hchain J₀ hJ₀ ↦ by
        refine ⟨sSup c, ⟨le_trans (hc hJ₀).1 (le_sSup hJ₀),
          Set.disjoint_left.mpr fun t htS htD ↦ ?_⟩, fun K hK ↦ le_sSup hK⟩
        obtain ⟨K, hKc, htK⟩ :=
          (PseudoMVIdeal.mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hchain.directedOn).mp htS
        exact Set.disjoint_left.mp (hc hKc).2 htK htD)
      I₀ hI₀_T
    obtain ⟨hI₀R, hRdisj⟩ := hRmax.prop
    have h1D : z ⊓ 1 ∈ D := ⟨1, hP₀prime.isProper, rfl⟩
    have hRne_top : R ≠ ⊤ := fun htop ↦
      Set.disjoint_left.mp hRdisj (htop ▸ PseudoMVIdeal.mem_top (z ⊓ 1)) h1D
    have hRprime : R.IsPrime := by
      refine ⟨hRne_top, fun u v huv ↦ ?_⟩
      by_contra! hnot
      obtain ⟨huR, hvR⟩ := hnot
      have hu_notT : R ⊔ PseudoMVIdeal.principal u ∉ T := fun hmem ↦
        huR ((hRmax.eq_of_le hmem le_sup_left) ▸
          (@le_sup_right (PseudoMVIdeal M) _ R _) (PseudoMVIdeal.mem_principal_self u))
      have hv_notT : R ⊔ PseudoMVIdeal.principal v ∉ T := fun hmem ↦
        hvR ((hRmax.eq_of_le hmem le_sup_left) ▸
          (@le_sup_right (PseudoMVIdeal M) _ R _) (PseudoMVIdeal.mem_principal_self v))
      have hex_u : ∃ d₁ ∈ D, d₁ ∈ R ⊔ PseudoMVIdeal.principal u := by
        by_contra h0; push Not at h0
        exact hu_notT ⟨hI₀R.trans le_sup_left, Set.disjoint_right.mpr h0⟩
      have hex_v : ∃ d₂ ∈ D, d₂ ∈ R ⊔ PseudoMVIdeal.principal v := by
        by_contra h0; push Not at h0
        exact hv_notT ⟨hI₀R.trans le_sup_left, Set.disjoint_right.mpr h0⟩
      obtain ⟨_, ⟨b₁, hb₁P₀, rfl⟩, hd₁⟩ := hex_u
      obtain ⟨_, ⟨b₂, hb₂P₀, rfl⟩, hd₂⟩ := hex_v
      have hb₁₂_notP₀ : b₁ ⊓ b₂ ∉ P₀ := fun h ↦ (hP₀prime.mem_or_mem h).elim hb₁P₀ hb₂P₀
      have hd₁₂_mem : z ⊓ (b₁ ⊓ b₂) ∈
          (R ⊔ PseudoMVIdeal.principal u) ⊓ (R ⊔ PseudoMVIdeal.principal v) :=
        ⟨(R ⊔ PseudoMVIdeal.principal u).mem_of_le (inf_le_inf_left z inf_le_left) hd₁,
         (R ⊔ PseudoMVIdeal.principal v).mem_of_le (inf_le_inf_left z inf_le_right) hd₂⟩
      rw [← sup_inf_left, PseudoMVIdeal.principal_inf,
        sup_eq_left.mpr (PseudoMVIdeal.principal_le_iff.mpr huv)] at hd₁₂_mem
      exact Set.disjoint_left.mp hRdisj hd₁₂_mem ⟨b₁ ⊓ b₂, hb₁₂_notP₀, rfl⟩
    have hR_le_P₀ : R ≤ P₀ := by
      intro w hwR
      by_contra hwP₀
      exact Set.disjoint_left.mp hRdisj (R.inf_mem_right z hwR) ⟨w, hwP₀, rfl⟩
    have hRS : (R : Set M)ᶜ ∈ S := ⟨R, hRprime, hR_le_P₀.trans hP₀Q, rfl⟩
    have hcompl_eq : (P₀ : Set M)ᶜ = (R : Set M)ᶜ :=
      hKmax.eq_of_le hRS (Set.compl_subset_compl.mpr hR_le_P₀)
    have hP₀_eq_R : P₀ = R := SetLike.coe_injective (compl_injective hcompl_eq)
    have hz1R : z ⊓ 1 ∈ R := R.inf_mem_left (hP₀_eq_R ▸ hzP₀) 1
    exact Set.disjoint_left.mp hRdisj hz1R h1D
  refine ⟨P₀, hP₀prime, fun u v ↦ ?_, hxP₀⟩
  rw [hchar, hchar]
  exact exists_congr fun b ↦ and_congr_right fun _ ↦ hpol b u v

/-- **Dvurečenskij's Six-Way Representability Theorem**: for any Georgescu–Iorgulescu pseudo
MV-algebra `M : Type u`, the following six conditions are pairwise equivalent:
1. `IsRepresentablePseudoMV M` ($\bigcap (\mathrm{Spec}(M) \cap \mathcal{N}(M)) = \{0\}$);
2. `Function.Injective (primeNormalQuotientPi M)`;
3. `M` embeds via an injective `PseudoMVHom` into a direct product `∀ j : J, L j` of pseudo
   MV-chains in `Type u`;
4. `∀ x y : M, pSubL x y ⊓ pSubR y x = 0` (equivalently
   `∀ x y : M, (pNegL (pNegL y) + pNegL x) ⊔ (pNegL y + x) = 1`);
5. `(PseudoMVIdeal.polar S).IsNormal` for every subset `S : Set M`;
6. `(PseudoMVIdeal.principalPolar a).IsNormal` for every element `a : M`. -/
theorem isRepresentablePseudoMV_tfae (M : Type u) [PseudoMVAlgebra M] :
    List.TFAE
      [IsRepresentablePseudoMV M,
       Function.Injective (primeNormalQuotientPi M),
       ∃ (J : Type u) (L : J → Type u) (_ : ∀ j : J, PseudoMVAlgebra (L j))
         (_ : ∀ j : J, IsPseudoMVChain (L j)) (φ : PseudoMVHom M (∀ j : J, L j)),
         Function.Injective φ,
       ∀ x y : M, pSubL x y ⊓ pSubR y x = 0,
       ∀ S : Set M, (PseudoMVIdeal.polar S).IsNormal,
       ∀ a : M, (PseudoMVIdeal.principalPolar a).IsNormal] := by
  tfae_have 1 ↔ 2 := by
    rw [isRepresentablePseudoMV_iff, (primeNormalQuotientPi M).injective_iff_ker_eq_bot,
      ker_primeNormalQuotientPi]
  tfae_have 2 → 3 := fun hinj ↦
    ⟨{P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal},
     fun P ↦ P.val.Quotient,
     inferInstance,
     isPseudoMVChain_primeNormalQuotient,
     primeNormalQuotientPi M,
     hinj⟩
  tfae_have 3 → 1 := by
    rintro ⟨J, L, instL, hchain, φ, hφ_inj⟩
    let _ := instL
    rw [isRepresentablePseudoMV_iff]
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    rw [PseudoMVIdeal.mem_bot]
    apply hφ_inj
    rw [map_zero]
    ext j
    have hPj_prime : ((PseudoMVHom.proj L j).comp φ).ker.IsPrime :=
      isPrime_of_comap_chain ((PseudoMVHom.proj L j).comp φ) (hchain j)
    have hPj_norm : ((PseudoMVHom.proj L j).comp φ).ker.IsNormal :=
      ((PseudoMVHom.proj L j).comp φ).isNormal_ker
    have hx_mem : x ∈ ((PseudoMVHom.proj L j).comp φ).ker :=
      PseudoMVIdeal.mem_sInf.mp hx _ ⟨hPj_prime, hPj_norm⟩
    exact hx_mem
  tfae_have 3 → 4 := by
    rintro ⟨J, L, instL, hchain, φ, hφ_inj⟩ x y
    let _ := instL
    apply hφ_inj
    rw [map_inf, map_pSubL, map_pSubR, map_zero]
    ext j
    exact pSubL_inf_pSubR_eq_zero_of_le_total (hchain j).le_total (φ x j) (φ y j)
  tfae_have 4 → 6 := principalPolar_normal_of_eq
  tfae_have 6 → 5 := fun hpol S ↦ by
    rw [PseudoMVIdeal.polar_eq_iInf_principalPolar]
    exact PseudoMVIdeal.isNormal_iInf fun a ↦ hpol a.val
  tfae_have 5 → 6 := fun hpol a ↦ hpol {a}
  tfae_have 6 → 1 := by
    intro hpol
    rw [isRepresentablePseudoMV_iff]
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    rw [PseudoMVIdeal.mem_bot]
    by_contra hx0
    obtain ⟨P, hPprime, hPnorm, hxP⟩ :=
      exists_prime_normal_notMem_of_principalPolar_normal hpol hx0
    exact hxP (PseudoMVIdeal.mem_sInf.mp hx P ⟨hPprime, hPnorm⟩)
  tfae_finish

/-- Equational characterization of `IsRepresentablePseudoMV M`:
`IsRepresentablePseudoMV M ↔ ∀ x y : M, pSubL x y ⊓ pSubR y x = 0`. -/
theorem isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero
    {M : Type u} [PseudoMVAlgebra M] :
    IsRepresentablePseudoMV M ↔ ∀ x y : M, pSubL x y ⊓ pSubR y x = 0 :=
  (isRepresentablePseudoMV_tfae M).out 1 4

/-- Join equational characterization of `IsRepresentablePseudoMV M`:
`IsRepresentablePseudoMV M ↔ ∀ x y : M, (pNegL (pNegL y) + pNegL x) ⊔ (pNegL y + x) = 1`. -/
theorem isRepresentablePseudoMV_iff_forall_sup_eq_one {M : Type u} [PseudoMVAlgebra M] :
    IsRepresentablePseudoMV M ↔
      ∀ x y : M, (pNegL (pNegL y) + pNegL x) ⊔ (pNegL y + x) = 1 :=
  isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero.trans
    forall_pSubL_inf_pSubR_eq_zero_iff_sup_eq_one

end PseudoMVAlgebra

export PseudoMVAlgebra (IsRepresentablePseudoMV)

end RepresentableDefinitionsAndTFAE

section VarietyClosureUniqueRootsAndWitnesses

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsRepresentablePseudoMV`. -/
theorem PseudoMVEquiv.isRepresentablePseudoMV_iff {M N : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] (e : PseudoMVEquiv M N) :
    IsRepresentablePseudoMV M ↔ IsRepresentablePseudoMV N := by
  rw [PseudoMVAlgebra.isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero,
    PseudoMVAlgebra.isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · apply EquivLike.injective e.symm
    rw [map_inf, map_pSubL, map_pSubR, map_zero]
    exact h (e.symm x) (e.symm y)
  · apply EquivLike.injective e
    rw [map_inf, map_pSubL, map_pSubR, map_zero]
    exact h (e x) (e y)

/-- Subalgebras of representable pseudo MV-algebras are representable. -/
theorem PseudoMVSubalgebra.isRepresentablePseudoMV {M : Type*} [PseudoMVAlgebra M]
    (hM : IsRepresentablePseudoMV M) (S : PseudoMVSubalgebra M) :
    IsRepresentablePseudoMV S := by
  rw [PseudoMVAlgebra.isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero] at hM ⊢
  intro x y
  apply S.subtypeHom_injective
  rw [map_inf, map_pSubL, map_pSubR, map_zero]
  exact hM x.val y.val

namespace PseudoMVAlgebra

/-- Binary products of representable pseudo MV-algebras are representable. -/
theorem IsRepresentablePseudoMV.prod {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (hM : IsRepresentablePseudoMV M) (hN : IsRepresentablePseudoMV N) :
    IsRepresentablePseudoMV (M × N) := by
  rw [isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero] at hM hN ⊢
  exact fun p q ↦ Prod.ext (hM p.1 q.1) (hN p.2 q.2)

/-- Arbitrary indexed direct products of representable pseudo MV-algebras are representable. -/
theorem IsRepresentablePseudoMV.pi {ι : Type*} {X : ι → Type*} [∀ i, PseudoMVAlgebra (X i)]
    (hX : ∀ i, IsRepresentablePseudoMV (X i)) :
    IsRepresentablePseudoMV (∀ i, X i) := by
  rw [isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero]
  exact fun f g ↦ funext fun i ↦
    (isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero.mp (hX i)) (f i) (g i)

/-- Surjective homomorphic images of representable pseudo MV-algebras are representable. -/
theorem IsRepresentablePseudoMV.of_surjective {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (hM : IsRepresentablePseudoMV M) {φ : PseudoMVHom M N} (hφ : Function.Surjective φ) :
    IsRepresentablePseudoMV N := by
  rw [isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero] at hM ⊢
  intro x y
  obtain ⟨a, rfl⟩ := hφ x
  obtain ⟨b, rfl⟩ := hφ y
  rw [← map_pSubL, ← map_pSubR, ← map_inf, hM a b, map_zero]

/-- Every representable pseudo MV-algebra enjoys unique extraction of roots (`HasUniqueRoots`). -/
theorem IsRepresentablePseudoMV.hasUniqueRoots {M : Type*} [PseudoMVAlgebra M]
    (hM : IsRepresentablePseudoMV M) : HasUniqueRoots M := by
  let G := UniversalGroup M
  let u := universalUnit M
  have hu : Order.IsStrongOrderUnit u := isStrongOrderUnit_universalUnit M
  let ev := universalUnitIntervalEquiv M
  have heq_γ : ∀ x y : UnitIntervalPseudoMV G u, pSubL x y ⊓ pSubR y x = 0 :=
    isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero.mp
      ((ev.isRepresentablePseudoMV_iff).mp hM)
  have hrep_G : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff hu).mpr heq_γ
  exact (ev.hasUniqueRoots_iff).mpr (hrep_G.hasUniqueRoots_unitInterval u)

/-- Every commutative pseudo MV-algebra is representable. -/
theorem isRepresentablePseudoMV_of_add_comm {M : Type*} [PseudoMVAlgebra M]
    (hcomm : ∀ x y : M, x + y = y + x) : IsRepresentablePseudoMV M :=
  ((isRepresentablePseudoMV_tfae M).out 6 1).mp
    fun a ↦ PseudoMVIdeal.isNormal_of_add_comm hcomm (PseudoMVIdeal.principalPolar a)

/-- Every linearly ordered pseudo MV-chain is representable. -/
theorem IsPseudoMVChain.isRepresentablePseudoMV {M : Type*} [PseudoMVAlgebra M]
    (hM : IsPseudoMVChain M) : IsRepresentablePseudoMV M :=
  isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero.mpr
    (pSubL_inf_pSubR_eq_zero_of_le_total hM.le_total)

end PseudoMVAlgebra

/-- Quotients of representable pseudo MV-algebras modulo normal ideals are representable. -/
theorem PseudoMVIdeal.isRepresentablePseudoMV_quotient {M : Type*} [PseudoMVAlgebra M]
    (hM : IsRepresentablePseudoMV M) (I : PseudoMVIdeal M) [I.IsNormalClass] :
    IsRepresentablePseudoMV I.Quotient :=
  hM.of_surjective I.quotientMkHom_surjective

/-- Every commutative Chang `MVAlgebra` is representable when viewed as a `PseudoMVAlgebra`. -/
theorem MVAlgebra.isRepresentablePseudoMV (A : Type*) [MVAlgebra A] :
    @IsRepresentablePseudoMV A (MVAlgebra.toPseudoMVAlgebra A) :=
  @PseudoMVAlgebra.isRepresentablePseudoMV_of_add_comm A (MVAlgebra.toPseudoMVAlgebra A)
    MVAlgebra.mvAdd_comm

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- For any representable $\ell$-group `G`, $\Gamma(G, u)$ is a representable pseudo MV-algebra. -/
theorem isRepresentablePseudoMV_of_isRepresentableLatticeGroup
    (hrep : IsRepresentableLatticeGroup G) :
    IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) := by
  rw [PseudoMVAlgebra.isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero]
  intro x y
  apply ext
  rw [val_inf, val_pSubL, val_pSubR, val_zero]
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective
  rw [map_inf, map_sup, map_sup, map_zero]
  ext P
  have htot : Std.Total (α := G ⧸ P.val) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.val).mpr fun _ _ hab ↦ P.property.mem_or_mem_of_inf_eq_zero hab
  simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]
  set f := LatticeAddMonoidHom.primeSubdirectPi G
  have hsub1 : f (x.val - y.val) P = f x.val P - f y.val P := by simp [map_sub]
  have hsub2 : f (-x.val + y.val) P = -f x.val P + f y.val P := by simp [map_add, map_neg]
  rw [hsub1, hsub2]
  rcases htot.total (f x.val P) (f y.val P) with hle | hle
  · have h0 : (f x.val P - f y.val P) ⊔ 0 = 0 := sup_eq_right.mpr (sub_nonpos.mpr hle)
    rw [h0, inf_eq_left.mpr le_sup_right]
  · have h0 : (-f x.val P + f y.val P) ⊔ 0 = 0 :=
      sup_eq_right.mpr (neg_add_le_iff_le_add.mpr (by simpa using hle))
    rw [h0, inf_eq_right.mpr le_sup_right]

/-- Under `hu : Order.IsStrongOrderUnit u`, `G` is a representable $\ell$-group if and only if
`UnitIntervalPseudoMV G u` is a representable pseudo MV-algebra. -/
theorem isRepresentableLatticeGroup_iff_isRepresentablePseudoMV
    (hu : Order.IsStrongOrderUnit u) :
    IsRepresentableLatticeGroup G ↔ IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) := by
  rw [isRepresentableLatticeGroup_iff hu,
    PseudoMVAlgebra.isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero]

/-- For any totally ordered $\ell$-group `G`, $\Gamma(G, u)$ is a representable pseudo
MV-algebra. -/
theorem isRepresentablePseudoMV_of_total [htot : Std.Total (α := G) (· ≤ ·)] :
    IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) :=
  PseudoMVAlgebra.isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero.mpr
    (PseudoMVAlgebra.pSubL_inf_pSubR_eq_zero_of_le_total fun x y ↦ htot.total x.val y.val)

/-- For any commutative $\ell$-group `A`, $\Gamma(A, u)$ is a representable pseudo MV-algebra. -/
theorem isRepresentablePseudoMV_of_addComm {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {v : A} [Fact (0 ≤ v)] :
    IsRepresentablePseudoMV (UnitIntervalPseudoMV A v) :=
  PseudoMVAlgebra.isRepresentablePseudoMV_of_add_comm fun x y ↦
    ext (by rw [val_add, val_add, add_comm])

end UnitIntervalPseudoMV

namespace PseudoMVAlgebra.TwistChang

/-- Negative witness: the twisted Komori–Chang algebra `TwistChang` is NOT representable:
at `x = upper 0 1` ($(1, 0, -1)$) and `y = upper 1 0` ($(1, -1, 0)$),
`pSubL x y ⊓ pSubR y x = lower 1 0 ⊓ lower 1 0 = lower 1 0 ≠ 0`. -/
theorem not_isRepresentablePseudoMV : ¬ IsRepresentablePseudoMV TwistChang := by
  rw [isRepresentablePseudoMV_iff_forall_pSubL_inf_pSubR_eq_zero]
  push Not
  refine ⟨upper 0 1, upper 1 0, ?_⟩
  have hL : pSubL (upper 0 1) (upper 1 0) = lower 1 0 := by
    rw [pSubL_def, pNegL_upper, pMul_def, pNegL_lower, pNegL_upper, upper_add_lower, pNegR_upper]
  have hR : pSubR (upper 1 0) (upper 0 1) = lower 1 0 := by
    rw [pSubR_def, pNegR_upper, pMul_def, pNegL_upper, pNegL_lower, lower_add_upper, pNegR_upper]
  rw [hL, hR, inf_idem, ← zero_eq]
  intro h
  cases h

end PseudoMVAlgebra.TwistChang

end VarietyClosureUniqueRootsAndWitnesses
