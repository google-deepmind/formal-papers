/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.CanonicalExtension.Basic

/-!
# Canonical Extensions: Antitone Operations and Galois Negation Extensions

This module develops the canonical $\sigma$- and $\pi$-extensions `antiSigma` and `antiPi` of
antitone unary operations `neg : A → A` on a preordered set `A` into `Order.CanonicalExtension A`
(following Dunn–Gehrke–Palmigiano), together with preservation of contravariant Galois adjunctions,
complete meet/join reversal, and involutivity (`neg (neg a) = a`).

All results are proved under standard Lean axioms.

## Main definitions

* `Order.CanonicalExtension.antiSigmaOpen`, `Order.CanonicalExtension.antiSigma`: the
  $\sigma$-extension of an antitone map `neg : A → A` to `Order.CanonicalExtension A`.
* `Order.CanonicalExtension.antiPiClosed`, `Order.CanonicalExtension.antiPi`: the
  $\pi$-extension of an antitone map `neg : A → A` to `Order.CanonicalExtension A`.

## Main results

* `Order.CanonicalExtension.antiSigma_le_iff_le`, `Order.CanonicalExtension.antiSigma_sInf`,
  `Order.CanonicalExtension.le_antiSigma_antiSigma`,
  `Order.CanonicalExtension.antiSigma_involutive`: contravariant left Galois adjunction,
  meet-to-join reversal, and involutivity preservation for `antiSigma`.
* `Order.CanonicalExtension.le_antiPi_iff_le`, `Order.CanonicalExtension.antiPi_sSup`,
  `Order.CanonicalExtension.antiPi_antiPi_le`, `Order.CanonicalExtension.antiPi_involutive`:
  contravariant right Galois adjunction, join-to-meet reversal, and involutivity preservation for
  `antiPi`.

## References

* [J. M. Dunn, M. Gehrke, and A. Palmigiano, *Canonical extensions and relational completeness
  of some substructural logics*][dunn_gehrke_palmigiano_2005] (2005), J. Symbolic Logic **70**(3),
  713–740, doi:10.2178/jsl/1122038911.
* [M. Gehrke and J. Harding, *Bounded Lattice Expansions*][gehrke_harding_2001] (2001),
  J. Algebra **238**(1), 345–371, doi:10.1006/jabr.2000.8622.
* [M. Gehrke and B. Jónsson, *Bounded distributive lattice expansions*][gehrke_jonsson_2004] (2004),
  Math. Scand. **94**, 13–45, doi:10.7146/math.scand.a-14428.
* Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
  et al., *Obligations and permissions, algebraically*, arXiv:2403.03148 (2024) (source licensed
  under CC BY 4.0).

## Tags

canonical extension, antitone operation, Galois negation, involution
-/

public section

universe u

open Set

namespace Order.CanonicalExtension

section Helpers

private lemma image_neg_filter_directed {A : Type u} [Preorder A] {neg : A → A}
    (hanti : Antitone neg) (F : Order.PFilter A) :
    (neg '' (F : Set A)).Nonempty ∧ DirectedOn (· ≤ ·) (neg '' (F : Set A)) := by
  refine ⟨F.nonempty.image neg, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hca, hcb⟩ := F.directed a ha b hb
  exact ⟨neg c, ⟨c, hc, rfl⟩, hanti hca, hanti hcb⟩

private lemma image_neg_ideal_directed {A : Type u} [Preorder A] {neg : A → A}
    (hanti : Antitone neg) (I : Order.Ideal A) :
    (neg '' (I : Set A)).Nonempty ∧ DirectedOn (· ≥ ·) (neg '' (I : Set A)) := by
  refine ⟨I.nonempty.image neg, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := I.directed a ha b hb
  exact ⟨neg c, ⟨c, hc, rfl⟩, hanti hac, hanti hbc⟩

end Helpers

/-! ### Antitone $\sigma$-extension -/

section AntiSigma

variable {A : Type u} [Preorder A]

/-- Intermediate $\sigma$-extension of a unary operation `neg : A → A` evaluated on an element
(intended open) `o : CanonicalExtension A`: `⋀ {toCE (neg a) | toCE a ≤ o}`. -/
@[expose]
def antiSigmaOpen (neg : A → A) (o : CanonicalExtension A) : CanonicalExtension A :=
  ⨅ (a : A) (_ : toCE a ≤ o), toCE (neg a)

/-- Definitional unfolding of `Order.CanonicalExtension.antiSigmaOpen`. -/
theorem antiSigmaOpen_def (neg : A → A) (o : CanonicalExtension A) :
    antiSigmaOpen neg o = ⨅ (a : A) (_ : toCE a ≤ o), toCE (neg a) := rfl

/-- Canonical $\sigma$-extension `neg^σ` of a unary (typically antitone) operation `neg : A → A`
on `Order.CanonicalExtension A`. -/
@[expose]
def antiSigma (neg : A → A) (u : CanonicalExtension A) : CanonicalExtension A :=
  ⨆ (o : CanonicalExtension A) (_ : IsOpen o ∧ u ≤ o), antiSigmaOpen neg o

/-- Definitional unfolding of `Order.CanonicalExtension.antiSigma`. -/
theorem antiSigma_def (neg : A → A) (u : CanonicalExtension A) :
    antiSigma neg u = ⨆ (o : CanonicalExtension A) (_ : IsOpen o ∧ u ≤ o),
      antiSigmaOpen neg o := rfl

/-- `antiSigmaOpen neg` is antitone in the open argument `o`. -/
theorem antiSigmaOpen_anti (neg : A → A) : Antitone (antiSigmaOpen neg) := by
  intro o₁ o₂ ho
  exact le_iInf₂ fun a ha ↦ iInf₂_le a (ha.trans ho)

/-- On an open element `o`, `antiSigma neg o` coincides with `antiSigmaOpen neg o`. -/
theorem antiSigma_of_isOpen (neg : A → A) {o : CanonicalExtension A} (ho : IsOpen o) :
    antiSigma neg o = antiSigmaOpen neg o := by
  refine le_antisymm (iSup₂_le fun o' ho' ↦ antiSigmaOpen_anti neg ho'.2) ?_
  exact le_iSup₂_of_le o ⟨ho, le_rfl⟩ le_rfl

/-- `antiSigma neg` is antitone on `Order.CanonicalExtension A`. -/
theorem antiSigma_anti (neg : A → A) : Antitone (antiSigma neg) := by
  intro u v huv
  exact iSup₂_le fun o ho ↦ le_iSup₂_of_le o ⟨ho.1, huv.trans ho.2⟩ le_rfl

/-- `antiSigma neg` extends an antitone operation `neg : A → A` along `toCE`. -/
@[simp, grind =]
theorem antiSigma_toCE {neg : A → A} (hanti : Antitone neg) (a : A) :
    antiSigma neg (toCE a) = toCE (neg a) := by
  rw [antiSigma_of_isOpen neg (isOpen_toCE a), antiSigmaOpen_def]
  refine le_antisymm (iInf₂_le a (le_refl (toCE a))) ?_
  exact le_iInf₂ fun b hb ↦ toCE_mono (hanti (toCE_le_toCE_iff.mp hb))

/-- When `o = openOfIdeal I`, `antiSigmaOpen neg o` is `⨅ b ∈ neg '' (I : Set A), toCE b`. -/
private theorem antiSigmaOpen_openOfIdeal {neg : A → A} (I : Order.Ideal A) :
    antiSigmaOpen neg (openOfIdeal I) = ⨅ b ∈ neg '' (I : Set A), toCE b := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ ?_
    rintro _ ⟨a, haI, rfl⟩
    exact iInf₂_le a (toCE_le_openOfIdeal_iff.mpr haI)
  · exact le_iInf₂ fun a ha ↦ iInf₂_le (neg a) ⟨a, toCE_le_openOfIdeal_iff.mp ha, rfl⟩

/-- When `neg` is antitone, `antiSigmaOpen neg` sends open elements to closed elements. -/
theorem isClosed_antiSigmaOpen {neg : A → A} (hanti : Antitone neg)
    {o : CanonicalExtension A} (ho : IsOpen o) :
    IsClosed (antiSigmaOpen neg o) := by
  rcases ho with ⟨I, rfl⟩
  rw [antiSigmaOpen_openOfIdeal I]
  have hd := image_neg_ideal_directed hanti I
  exact isClosed_iInf_of_directed hd.1 hd.2

/-- When `neg` is antitone, `antiSigma neg` maps open elements to closed elements. -/
theorem isClosed_antiSigma_of_isOpen {neg : A → A} (hanti : Antitone neg)
    {o : CanonicalExtension A} (ho : IsOpen o) :
    IsClosed (antiSigma neg o) := by
  rw [antiSigma_of_isOpen neg ho]
  exact isClosed_antiSigmaOpen hanti ho

section GaloisLeft

variable {neg : A → A} (hanti : Antitone neg) (hadj : ∀ a b : A, neg a ≤ b ↔ neg b ≤ a)
include hanti hadj

/-- Preservation of contravariant left Galois adjunction: if `neg` is antitone and satisfies
`∀ a b, neg a ≤ b ↔ neg b ≤ a`, then `antiSigma neg` satisfies the same adjunction on
`Order.CanonicalExtension A`. -/
theorem antiSigma_le_iff_le (u v : CanonicalExtension A) :
    antiSigma neg u ≤ v ↔ antiSigma neg v ≤ u := by
  suffices h : ∀ x y : CanonicalExtension A, antiSigma neg x ≤ y → antiSigma neg y ≤ x from
    ⟨h u v, h v u⟩
  intro x y hxy
  refine iSup₂_le fun o₂ ho₂ ↦ ?_
  rw [le_iff_forall_le_isOpen]
  intro o₁ ho₁ hxo₁
  -- Step 1: reduce `antiSigma neg o₁ ≤ o₂` to ideal compactness on `I₁`, `I₂`.
  have ho₁₂ : antiSigmaOpen neg o₁ ≤ o₂ :=
    calc antiSigmaOpen neg o₁
        = antiSigma neg o₁ := (antiSigma_of_isOpen neg ho₁).symm
      _ ≤ antiSigma neg x := antiSigma_anti neg hxo₁
      _ ≤ y := hxy
      _ ≤ o₂ := ho₂.2
  rcases ho₁ with ⟨I₁, rfl⟩
  rcases ho₂.1 with ⟨I₂, rfl⟩
  rw [antiSigmaOpen_openOfIdeal I₁, openOfIdeal_eq_iSup I₂] at ho₁₂
  -- Step 2: apply directed compactness and flip via the contravariant Galois adjunction.
  have hd₁ := image_neg_ideal_directed hanti I₁
  obtain ⟨_, ⟨a, ha₁, rfl⟩, b, hb₂, hab⟩ :=
    (iInf_le_iSup_of_directed hd₁.1 hd₁.2 I₂.nonempty I₂.directed).mp ho₁₂
  have hba : neg b ≤ a := (hadj a b).mp hab
  calc antiSigmaOpen neg (openOfIdeal I₂)
      ≤ toCE (neg b) := iInf₂_le b (toCE_le_openOfIdeal_iff.mpr hb₂)
    _ ≤ toCE a := toCE_mono hba
    _ ≤ openOfIdeal I₁ := toCE_le_openOfIdeal_iff.mpr ha₁

/-- Under `∀ a b, neg a ≤ b ↔ neg b ≤ a`, `antiSigma neg` sends arbitrary infima to suprema. -/
theorem antiSigma_sInf (S : Set (CanonicalExtension A)) :
    antiSigma neg (sInf S) = sSup (antiSigma neg '' S) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [antiSigma_le_iff_le hanti hadj]
    refine le_sInf fun x hx ↦ ?_
    rw [← antiSigma_le_iff_le hanti hadj]
    exact le_sSup (Set.mem_image_of_mem _ hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact antiSigma_anti neg (sInf_le hx)

/-- Indexed infimum form of `Order.CanonicalExtension.antiSigma_sInf`. -/
theorem antiSigma_iInf {ι : Sort*} (f : ι → CanonicalExtension A) :
    antiSigma neg (⨅ i, f i) = ⨆ i, antiSigma neg (f i) := by
  rw [iInf, iSup, antiSigma_sInf hanti hadj, ← Set.range_comp]
  rfl

/-- Under `∀ a b, neg a ≤ b ↔ neg b ≤ a`, `antiSigma neg` maps binary meets to binary joins. -/
@[simp]
theorem antiSigma_inf (u v : CanonicalExtension A) :
    antiSigma neg (u ⊓ v) = antiSigma neg u ⊔ antiSigma neg v := by
  have h := antiSigma_sInf hanti hadj {u, v}
  simpa only [sInf_pair, Set.image_pair, sSup_pair] using h

/-- Under `∀ a b, neg a ≤ b ↔ neg b ≤ a`, `antiSigma neg ⊤ = ⊥`. -/
@[simp]
theorem antiSigma_top : antiSigma neg (⊤ : CanonicalExtension A) = ⊥ := by
  have h := antiSigma_sInf hanti hadj ∅
  simpa only [sInf_empty, Set.image_empty, sSup_empty] using h

private lemma antiSigma_closedOfFilter_eq (F : Order.PFilter A) :
    antiSigma neg (closedOfFilter F) = ⨆ b ∈ neg '' (F : Set A), toCE b := by
  rw [closedOfFilter_eq_iInf, ← sInf_image, antiSigma_sInf hanti hadj, ← Set.image_comp, sSup_image]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le ?_)
  · change antiSigma neg (toCE a) ≤ _
    rw [antiSigma_toCE hanti a]
    exact le_iSup₂_of_le (neg a) ⟨a, ha, rfl⟩ le_rfl
  · rintro _ ⟨a, ha, rfl⟩
    exact le_iSup₂_of_le a ha (antiSigma_toCE hanti a).ge

/-- Under `∀ a b, neg a ≤ b ↔ neg b ≤ a`, `antiSigma neg` maps closed elements to open elements. -/
theorem isOpen_antiSigma_of_isClosed {k : CanonicalExtension A} (hk : IsClosed k) :
    IsOpen (antiSigma neg k) := by
  rcases hk with ⟨F, rfl⟩
  rw [antiSigma_closedOfFilter_eq hanti hadj F]
  have hd := image_neg_filter_directed hanti F
  exact isOpen_iSup_of_directed hd.1 hd.2

/-- Under `∀ a b, neg a ≤ b ↔ neg b ≤ a`, `antiSigma neg (antiSigma neg u) ≤ u` for all `u`. -/
theorem antiSigma_antiSigma_le (u : CanonicalExtension A) :
    antiSigma neg (antiSigma neg u) ≤ u :=
  (antiSigma_le_iff_le hanti hadj (antiSigma neg u) u).mpr le_rfl

/-- If in addition `∀ a : A, a ≤ neg (neg a)`, then `u ≤ antiSigma neg (antiSigma neg u)` for all
`u : CanonicalExtension A`. -/
theorem le_antiSigma_antiSigma (hinv : ∀ a : A, a ≤ neg (neg a)) (u : CanonicalExtension A) :
    u ≤ antiSigma neg (antiSigma neg u) := by
  have hk : ∀ k : CanonicalExtension A, IsClosed k → k ≤ antiSigma neg (antiSigma neg k) := by
    intro k hk
    have hopen : IsOpen (antiSigma neg k) := isOpen_antiSigma_of_isClosed hanti hadj hk
    rcases hk with ⟨F, rfl⟩
    have hd := image_neg_filter_directed hanti F
    rw [antiSigma_of_isOpen neg hopen, antiSigmaOpen_def]
    refine le_iInf₂ fun a ha ↦ ?_
    rw [antiSigma_closedOfFilter_eq hanti hadj F] at ha
    obtain ⟨_, ⟨d, hdF, rfl⟩, had⟩ := (toCE_le_iSup_of_directed hd.1 hd.2).mp ha
    exact (closedOfFilter_le_toCE_iff.mpr hdF).trans (toCE_mono ((hinv d).trans (hanti had)))
  conv_lhs => rw [eq_sSup_isClosed u]
  refine sSup_le ?_
  rintro k ⟨hk_closed, hku⟩
  exact (hk k hk_closed).trans (antiSigma_anti neg (antiSigma_anti neg hku))

/-- If `neg` is antitone, satisfies `∀ a b, neg a ≤ b ↔ neg b ≤ a`, and `∀ a, a ≤ neg (neg a)`
(which yields order-equivalence `neg (neg a) ≤ a ∧ a ≤ neg (neg a)` in a `Preorder`, and is
equivalent to `Function.Involutive neg` when `A` is a `PartialOrder`), then `antiSigma neg` is
involutive on `Order.CanonicalExtension A`. -/
theorem antiSigma_involutive (hinv : ∀ a : A, a ≤ neg (neg a)) :
    Function.Involutive (antiSigma neg) := fun u ↦
  le_antisymm (antiSigma_antiSigma_le hanti hadj u) (le_antiSigma_antiSigma hanti hadj hinv u)

end GaloisLeft

end AntiSigma

/-! ### Antitone $\pi$-extension -/

section AntiPi

variable {A : Type u} [Preorder A]

/-- Intermediate $\pi$-extension of a unary operation `neg : A → A` evaluated on an element
(intended closed) `k : CanonicalExtension A`: `⋁ {toCE (neg a) | k ≤ toCE a}`. -/
@[expose]
def antiPiClosed (neg : A → A) (k : CanonicalExtension A) : CanonicalExtension A :=
  ⨆ (a : A) (_ : k ≤ toCE a), toCE (neg a)

/-- Definitional unfolding of `Order.CanonicalExtension.antiPiClosed`. -/
theorem antiPiClosed_def (neg : A → A) (k : CanonicalExtension A) :
    antiPiClosed neg k = ⨆ (a : A) (_ : k ≤ toCE a), toCE (neg a) := rfl

/-- Canonical $\pi$-extension `neg^π` of a unary (typically antitone) operation `neg : A → A`
on `Order.CanonicalExtension A`. -/
@[expose]
def antiPi (neg : A → A) (u : CanonicalExtension A) : CanonicalExtension A :=
  ⨅ (k : CanonicalExtension A) (_ : IsClosed k ∧ k ≤ u), antiPiClosed neg k

/-- Definitional unfolding of `Order.CanonicalExtension.antiPi`. -/
theorem antiPi_def (neg : A → A) (u : CanonicalExtension A) :
    antiPi neg u = ⨅ (k : CanonicalExtension A) (_ : IsClosed k ∧ k ≤ u),
      antiPiClosed neg k := rfl

/-- `antiPiClosed neg` is antitone in the closed argument `k`. -/
theorem antiPiClosed_anti (neg : A → A) : Antitone (antiPiClosed neg) := by
  intro k₁ k₂ hk
  exact iSup₂_le fun a ha ↦ le_iSup₂_of_le a (hk.trans ha) le_rfl

/-- On a closed element `k`, `antiPi neg k` coincides with `antiPiClosed neg k`. -/
theorem antiPi_of_isClosed (neg : A → A) {k : CanonicalExtension A} (hk : IsClosed k) :
    antiPi neg k = antiPiClosed neg k := by
  refine le_antisymm (iInf₂_le k ⟨hk, le_rfl⟩) ?_
  exact le_iInf₂ fun _ hk' ↦ antiPiClosed_anti neg hk'.2

/-- `antiPi neg` is antitone on `Order.CanonicalExtension A`. -/
theorem antiPi_anti (neg : A → A) : Antitone (antiPi neg) := by
  intro u v huv
  exact le_iInf₂ fun k hk ↦ iInf₂_le k ⟨hk.1, hk.2.trans huv⟩

/-- `antiPi neg` extends an antitone operation `neg : A → A` along `toCE`. -/
@[simp, grind =]
theorem antiPi_toCE {neg : A → A} (hanti : Antitone neg) (a : A) :
    antiPi neg (toCE a) = toCE (neg a) := by
  rw [antiPi_of_isClosed neg (isClosed_toCE a), antiPiClosed_def]
  refine le_antisymm ?_ (le_iSup₂_of_le a le_rfl le_rfl)
  exact iSup₂_le fun b hb ↦ toCE_mono (hanti (toCE_le_toCE_iff.mp hb))

private theorem antiPiClosed_closedOfFilter (neg : A → A) (F : Order.PFilter A) :
    antiPiClosed neg (closedOfFilter F) = ⨆ b ∈ neg '' (F : Set A), toCE b := by
  refine le_antisymm ?_ (iSup₂_le ?_)
  · exact iSup₂_le fun a ha ↦ le_iSup₂_of_le (neg a) ⟨a, closedOfFilter_le_toCE_iff.mp ha, rfl⟩
      le_rfl
  · rintro _ ⟨a, haF, rfl⟩
    exact le_iSup₂_of_le a (closedOfFilter_le_toCE_iff.mpr haF) le_rfl

/-- When `neg` is antitone, `antiPiClosed neg` sends closed elements to open elements. -/
theorem isOpen_antiPiClosed {neg : A → A} (hanti : Antitone neg)
    {k : CanonicalExtension A} (hk : IsClosed k) :
    IsOpen (antiPiClosed neg k) := by
  rcases hk with ⟨F, rfl⟩
  rw [antiPiClosed_closedOfFilter neg F]
  have hd := image_neg_filter_directed hanti F
  exact isOpen_iSup_of_directed hd.1 hd.2

/-- When `neg` is antitone, `antiPi neg` maps closed elements to open elements. -/
theorem isOpen_antiPi_of_isClosed {neg : A → A} (hanti : Antitone neg)
    {k : CanonicalExtension A} (hk : IsClosed k) :
    IsOpen (antiPi neg k) := by
  rw [antiPi_of_isClosed neg hk]
  exact isOpen_antiPiClosed hanti hk

section GaloisRight

variable {neg : A → A} (hanti : Antitone neg) (hadj : ∀ a b : A, a ≤ neg b ↔ b ≤ neg a)
include hanti hadj

/-- Preservation of contravariant right Galois adjunction: if `neg` is antitone and satisfies
`∀ a b, a ≤ neg b ↔ b ≤ neg a`, then `antiPi neg` satisfies the same adjunction on
`Order.CanonicalExtension A`. -/
theorem le_antiPi_iff_le (u v : CanonicalExtension A) :
    u ≤ antiPi neg v ↔ v ≤ antiPi neg u := by
  suffices h : ∀ x y : CanonicalExtension A, x ≤ antiPi neg y → y ≤ antiPi neg x from
    ⟨h u v, h v u⟩
  intro x y hxy
  refine le_iInf₂ fun k₁ hk₁ ↦ ?_
  rw [le_iff_forall_isClosed_le]
  intro k₂ hk₂ hk₂y
  -- Step 1: reduce `k₁ ≤ antiPi neg k₂` to filter compactness on `F₁`, `F₂`.
  have hk₁₂ : k₁ ≤ antiPiClosed neg k₂ :=
    calc k₁
        ≤ x := hk₁.2
      _ ≤ antiPi neg y := hxy
      _ ≤ antiPi neg k₂ := antiPi_anti neg hk₂y
      _ = antiPiClosed neg k₂ := antiPi_of_isClosed neg hk₂
  rcases hk₁.1 with ⟨F₁, rfl⟩
  rcases hk₂ with ⟨F₂, rfl⟩
  rw [closedOfFilter_eq_iInf F₁, antiPiClosed_closedOfFilter neg F₂] at hk₁₂
  -- Step 2: apply directed compactness and flip via the contravariant Galois adjunction.
  have hd₂ := image_neg_filter_directed hanti F₂
  obtain ⟨a, ha₁, _, ⟨b, hb₂, rfl⟩, hab⟩ :=
    (iInf_le_iSup_of_directed F₁.nonempty F₁.directed hd₂.1 hd₂.2).mp hk₁₂
  have hba : b ≤ neg a := (hadj a b).mp hab
  calc closedOfFilter F₂
      ≤ toCE b := closedOfFilter_le_toCE_iff.mpr hb₂
    _ ≤ toCE (neg a) := toCE_mono hba
    _ ≤ antiPiClosed neg (closedOfFilter F₁) :=
        le_iSup₂_of_le a (closedOfFilter_le_toCE_iff.mpr ha₁) le_rfl

/-- Under `∀ a b, a ≤ neg b ↔ b ≤ neg a`, `antiPi neg` sends arbitrary suprema to infima. -/
theorem antiPi_sSup (S : Set (CanonicalExtension A)) :
    antiPi neg (sSup S) = sInf (antiPi neg '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact antiPi_anti neg (le_sSup hx)
  · rw [le_antiPi_iff_le hanti hadj]
    refine sSup_le fun x hx ↦ ?_
    rw [← le_antiPi_iff_le hanti hadj]
    exact sInf_le (Set.mem_image_of_mem _ hx)

/-- Indexed supremum form of `Order.CanonicalExtension.antiPi_sSup`. -/
theorem antiPi_iSup {ι : Sort*} (f : ι → CanonicalExtension A) :
    antiPi neg (⨆ i, f i) = ⨅ i, antiPi neg (f i) := by
  rw [iSup, iInf, antiPi_sSup hanti hadj, ← Set.range_comp]
  rfl

/-- Under `∀ a b, a ≤ neg b ↔ b ≤ neg a`, `antiPi neg` maps binary joins to binary meets. -/
@[simp]
theorem antiPi_sup (u v : CanonicalExtension A) :
    antiPi neg (u ⊔ v) = antiPi neg u ⊓ antiPi neg v := by
  have h := antiPi_sSup hanti hadj {u, v}
  simpa only [sSup_pair, Set.image_pair, sInf_pair] using h

/-- Under `∀ a b, a ≤ neg b ↔ b ≤ neg a`, `antiPi neg ⊥ = ⊤`. -/
@[simp]
theorem antiPi_bot : antiPi neg (⊥ : CanonicalExtension A) = ⊤ := by
  have h := antiPi_sSup hanti hadj ∅
  simpa only [sSup_empty, Set.image_empty, sInf_empty] using h

private lemma antiPi_openOfIdeal_eq (I : Order.Ideal A) :
    antiPi neg (openOfIdeal I) = ⨅ b ∈ neg '' (I : Set A), toCE b := by
  rw [openOfIdeal_eq_iSup, ← sSup_image, antiPi_sSup hanti hadj, ← Set.image_comp, sInf_image]
  refine le_antisymm (le_iInf₂ ?_) (le_iInf₂ fun a ha ↦ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact (iInf₂_le a ha).trans (antiPi_toCE hanti a).le
  · change _ ≤ antiPi neg (toCE a)
    rw [antiPi_toCE hanti a]
    exact iInf₂_le (neg a) ⟨a, ha, rfl⟩

/-- Under `∀ a b, a ≤ neg b ↔ b ≤ neg a`, `antiPi neg` maps open elements to closed elements. -/
theorem isClosed_antiPi_of_isOpen {o : CanonicalExtension A} (ho : IsOpen o) :
    IsClosed (antiPi neg o) := by
  rcases ho with ⟨I, rfl⟩
  rw [antiPi_openOfIdeal_eq hanti hadj I]
  have hd := image_neg_ideal_directed hanti I
  exact isClosed_iInf_of_directed hd.1 hd.2

/-- Under `∀ a b, a ≤ neg b ↔ b ≤ neg a`, `u ≤ antiPi neg (antiPi neg u)` for all `u`. -/
theorem le_antiPi_antiPi (u : CanonicalExtension A) :
    u ≤ antiPi neg (antiPi neg u) :=
  (le_antiPi_iff_le hanti hadj u (antiPi neg u)).mpr le_rfl

/-- If in addition `∀ a : A, neg (neg a) ≤ a`, then `antiPi neg (antiPi neg u) ≤ u` for all
`u : CanonicalExtension A`. -/
theorem antiPi_antiPi_le (hinv : ∀ a : A, neg (neg a) ≤ a) (u : CanonicalExtension A) :
    antiPi neg (antiPi neg u) ≤ u := by
  have ho : ∀ o : CanonicalExtension A, IsOpen o → antiPi neg (antiPi neg o) ≤ o := by
    intro o ho
    have hclosed : IsClosed (antiPi neg o) := isClosed_antiPi_of_isOpen hanti hadj ho
    rcases ho with ⟨I, rfl⟩
    have hd := image_neg_ideal_directed hanti I
    rw [antiPi_of_isClosed neg hclosed, antiPiClosed_def]
    refine iSup₂_le fun a ha ↦ ?_
    rw [antiPi_openOfIdeal_eq hanti hadj I] at ha
    obtain ⟨_, ⟨d, hdI, rfl⟩, had⟩ := (iInf_le_toCE_of_directed hd.1 hd.2).mp ha
    exact (toCE_mono ((hanti had).trans (hinv d))).trans (toCE_le_openOfIdeal_iff.mpr hdI)
  conv_rhs => rw [eq_sInf_isOpen u]
  refine le_sInf ?_
  rintro o ⟨ho_open, huo⟩
  exact (antiPi_anti neg (antiPi_anti neg huo)).trans (ho o ho_open)

/-- If `neg` is antitone, satisfies `∀ a b, a ≤ neg b ↔ b ≤ neg a`, and `∀ a, neg (neg a) ≤ a`
(which yields order-equivalence `neg (neg a) ≤ a ∧ a ≤ neg (neg a)` in a `Preorder`, and is
equivalent to `Function.Involutive neg` when `A` is a `PartialOrder`), then `antiPi neg` is
involutive on `Order.CanonicalExtension A`. -/
theorem antiPi_involutive (hinv : ∀ a : A, neg (neg a) ≤ a) :
    Function.Involutive (antiPi neg) := fun u ↦
  le_antisymm (antiPi_antiPi_le hanti hadj hinv u) (le_antiPi_antiPi hanti hadj u)

end GaloisRight

end AntiPi

section Sanity

example :
    Function.Involutive (antiSigma (A := Bool) Bool.not) ∧
      Function.Involutive (antiPi (A := Bool) Bool.not) := by
  have hanti : Antitone Bool.not := by decide
  have hleft : ∀ a b : Bool, Bool.not a ≤ b ↔ Bool.not b ≤ a := by decide
  have hright : ∀ a b : Bool, a ≤ Bool.not b ↔ b ≤ Bool.not a := by decide
  have hinv₁ : ∀ a : Bool, a ≤ Bool.not (Bool.not a) := by decide
  have hinv₂ : ∀ a : Bool, Bool.not (Bool.not a) ≤ a := by decide
  exact ⟨antiSigma_involutive hanti hleft hinv₁, antiPi_involutive hanti hright hinv₂⟩

end Sanity

end Order.CanonicalExtension
